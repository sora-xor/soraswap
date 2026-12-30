const BRIDGE_CONTRACT_KEY = "bridge.sccp_bridge";
const DEFAULT_GAS_LIMIT = 1500000;
const NESTED_VIEW_GAS_LIMIT = 50_000_000;
const DEFAULT_TRANSACTION_POLL_INTERVAL_MS = 4000;
const DEFAULT_TRANSACTION_POLL_TIMEOUT_MS = 5 * 60 * 1000;
const TRANSACTION_TIMEOUT_STATUS = "TimedOut";
const TRANSACTION_HASH = /^(?!0{64}$)[0-9a-f]{64}$/;
const FAILURE_STATUSES = new Set(["Rejected", "Expired"]);
const TAIRA_CHAIN_ID = "fc56984b-2be7-431d-840e-21514d1883f0";
const TAIRA_XOR_ALIAS = "xor#universal";
const TAIRA_XOR_ASSET_DEFINITION_ID = "6TEAJqbb8oEPmLncoNiMRbLEK6tw";
const TAIRA_XOR_SCALE = 9;
const STORAGE_KEYS = {
  recentRequests: "soraswap.contractConsole.recentRequests.v1",
  transactionStatuses: "soraswap.contractConsole.transactionStatuses.v1",
  bridgeBookmarks: "soraswap.contractConsole.bridgeBookmarks.v1",
  proofLookups: "soraswap.contractConsole.proofLookups.v1",
};

const state = {
  catalog: null,
  catalogReady: false,
  catalogRequest: 0,
  environments: [],
  currentEnvironment: null,
  currentContracts: [],
  filteredContracts: [],
  currentContract: null,
  currentEntrypoint: null,
  readIdentity: null,
  bridgeSnapshot: null,
  bridgeAssetDefinition: null,
  bridgeAssetResolutionTimer: null,
  sccpCapabilities: null,
  sccpRegistry: null,
  proofLookup: {
    messageId: "",
    bundle: null,
    messageStatus: null,
  },
  remoteTransactionHistory: null,
  transactionPolls: new Map(),
  activeRequest: null,
  requestHash: null,
  local: {
    recentRequests: loadStorage(STORAGE_KEYS.recentRequests, []),
    transactionStatuses: loadStorage(STORAGE_KEYS.transactionStatuses, {}),
    bridgeBookmarks: loadStorage(STORAGE_KEYS.bridgeBookmarks, defaultBridgeBookmarks()),
    proofLookups: loadStorage(STORAGE_KEYS.proofLookups, []),
  },
};

const environmentSelect = document.querySelector("#environment-select");
const environmentSummary = document.querySelector("#environment-summary");
const contractFilter = document.querySelector("#contract-filter");
const contractSelect = document.querySelector("#contract-select");
const contractAddressDisplay = document.querySelector("#contract-address-display");
const contractDataspaceDisplay = document.querySelector("#contract-dataspace-display");
const contractDeployNonceDisplay = document.querySelector("#contract-deploy-nonce-display");
const contractVerificationDisplay = document.querySelector("#contract-verification-display");
const contractSourceDisplay = document.querySelector("#contract-source-display");
const contractManifestDisplay = document.querySelector("#contract-manifest-display");
const entrypointSelect = document.querySelector("#entrypoint-select");
const entrypointSummary = document.querySelector("#entrypoint-summary");
const modeDisplay = document.querySelector("#mode-display");
const gasLimitInput = document.querySelector("#gas-limit-input");
const authorityInput = document.querySelector("#authority-input");
const contractAddressInput = document.querySelector("#contract-address-input");
const payloadInput = document.querySelector("#payload-input");
const requestStatus = document.querySelector("#request-status");
const requestPreview = document.querySelector("#request-preview");
const responsePreview = document.querySelector("#response-preview");
const refreshCatalogButton = document.querySelector("#refresh-catalog");
const templatePayloadButton = document.querySelector("#template-payload");
const clearPayloadButton = document.querySelector("#clear-payload");
const runRequestButton = document.querySelector("#run-request");
const copyRequestButton = document.querySelector("#copy-request");
const copyResponseButton = document.querySelector("#copy-response");

const transactionSummary = document.querySelector("#transaction-summary");
const refreshTransactionHistoryButton = document.querySelector("#refresh-transaction-history");
const clearLocalHistoryButton = document.querySelector("#clear-local-history");
const clearOperatorStateButton = document.querySelector("#clear-operator-state");
const transactionHistoryList = document.querySelector("#transaction-history-list");
const remoteTransactionHistoryPreview = document.querySelector("#remote-transaction-history-preview");

const bridgeSummary = document.querySelector("#bridge-summary");
const bridgeAssetKeyInput = document.querySelector("#bridge-asset-key-input");
const bridgeRouteInput = document.querySelector("#bridge-route-input");
const bridgeTransferInput = document.querySelector("#bridge-transfer-input");
const bridgeMessageIdInput = document.querySelector("#bridge-message-id-input");
const bookmarkCurrentBridgeButton = document.querySelector("#bookmark-current-bridge");
const clearBridgeBookmarksButton = document.querySelector("#clear-bridge-bookmarks");
const bookmarkAssetKeySelect = document.querySelector("#bookmark-asset-key-select");
const bookmarkRouteSelect = document.querySelector("#bookmark-route-select");
const bookmarkTransferSelect = document.querySelector("#bookmark-transfer-select");
const bookmarkMessageIdSelect = document.querySelector("#bookmark-message-id-select");
const selectBridgeContractButton = document.querySelector("#select-bridge-contract");
const refreshBridgeSnapshotButton = document.querySelector("#refresh-bridge-snapshot");
const bridgeSnapshotPreview = document.querySelector("#bridge-snapshot-preview");
const copyBridgeSnapshotButton = document.querySelector("#copy-bridge-snapshot");
const bridgeTemplateButtons = Array.from(document.querySelectorAll("[data-bridge-template]"));
const bridgeActionSelect = document.querySelector("#bridge-action-select");
const bridgeAssetDefinitionInput = document.querySelector("#bridge-asset-definition-input");
const bridgeVaultAccountInput = document.querySelector("#bridge-vault-account-input");
const bridgeRecipientInput = document.querySelector("#bridge-recipient-input");
const bridgeHomeDomainInput = document.querySelector("#bridge-home-domain-input");
const bridgeRemoteDomainInput = document.querySelector("#bridge-remote-domain-input");
const bridgeDecimalsInput = document.querySelector("#bridge-decimals-input");
const bridgeAmountInput = document.querySelector("#bridge-amount-input");
const bridgeActionSummary = document.querySelector("#bridge-action-summary");
const bridgeValidationSummary = document.querySelector("#bridge-validation-summary");
const buildBridgeRequestButton = document.querySelector("#build-bridge-request");

const proofStatusSummary = document.querySelector("#proof-status-summary");
const refreshSccpDiscoveryButton = document.querySelector("#refresh-sccp-discovery");
const sccpCounterpartyList = document.querySelector("#sccp-counterparty-list");
const sccpCapabilitiesPreview = document.querySelector("#sccp-capabilities-preview");
const sccpRegistryPreview = document.querySelector("#sccp-registry-preview");
const proofLookupMessageIdInput = document.querySelector("#proof-lookup-message-id-input");
const recentProofLookupSelect = document.querySelector("#recent-proof-lookup-select");
const lookupSccpAllButton = document.querySelector("#lookup-sccp-all");
const lookupSccpBundleButton = document.querySelector("#lookup-sccp-bundle");
const lookupSccpMessageStatusButton = document.querySelector("#lookup-sccp-message-status");
const proofLookupSummary = document.querySelector("#proof-lookup-summary");
const sccpBundlePreview = document.querySelector("#sccp-bundle-preview");
const sccpMessageStatusPreview = document.querySelector("#sccp-message-status-preview");

const signedConfirmationDialog = document.querySelector("#signed-confirmation-dialog");
const confirmationDetailList = document.querySelector("#confirmation-detail-list");
const confirmationWarning = document.querySelector("#confirmation-warning");
const confirmationPayload = document.querySelector("#confirmation-payload");

function defaultBridgeBookmarks() {
  return {
    assetKeys: [],
    routes: [],
    transfers: [],
    messageIds: [],
  };
}

function loadStorage(key, fallback) {
  try {
    const raw = window.localStorage.getItem(key);
    if (!raw) {
      return cloneJson(fallback);
    }
    const parsed = JSON.parse(raw);
    return parsed == null ? cloneJson(fallback) : parsed;
  } catch (error) {
    return cloneJson(fallback);
  }
}

function saveStorage(key, value) {
  try {
    window.localStorage.setItem(key, JSON.stringify(value));
  } catch (error) {
    console.warn("Browser storage unavailable. Keeping the operator session in memory.", error);
  }
}

function persistLocalState() {
  saveStorage(STORAGE_KEYS.recentRequests, state.local.recentRequests);
  saveStorage(STORAGE_KEYS.transactionStatuses, state.local.transactionStatuses);
  saveStorage(STORAGE_KEYS.bridgeBookmarks, state.local.bridgeBookmarks);
  saveStorage(STORAGE_KEYS.proofLookups, state.local.proofLookups);
}

function cloneJson(value) {
  return JSON.parse(JSON.stringify(value));
}

function prettyJson(value) {
  return JSON.stringify(value, null, 2);
}

function runtimeConfig() {
  const value = window.__SORASWAP_CONTRACT_CONSOLE_CONFIG__;
  return value && typeof value === "object" ? value : {};
}

function positiveRuntimeNumber(key, fallback) {
  const raw = Number(runtimeConfig()[key]);
  return Number.isFinite(raw) && raw > 0 ? raw : fallback;
}

function transactionPollIntervalMs() {
  return positiveRuntimeNumber("transactionPollIntervalMs", DEFAULT_TRANSACTION_POLL_INTERVAL_MS);
}

function transactionPollTimeoutMs() {
  return positiveRuntimeNumber("transactionPollTimeoutMs", DEFAULT_TRANSACTION_POLL_TIMEOUT_MS);
}

function setBanner(element, text, kind = "muted") {
  // Facts joined by " | " each get a line of their own on screen. The text itself stays the same.
  element.replaceChildren(...String(text).split(" | ").flatMap((fact, index, facts) => {
    const entry = document.createElement("span");
    entry.className = "fact";
    const [label] = (facts.length > 1 && fact.match(/^[A-Za-z][\w ]{1,22}: /)) || [""];
    if (label) {
      const name = document.createElement("span");
      name.className = "fact-name";
      name.textContent = label;
      entry.append(name);
    }
    entry.append(fact.slice(label.length));
    if (!index) return [entry];
    const divider = document.createElement("span");
    divider.className = "fact-divider";
    divider.textContent = " | ";
    return [divider, entry];
  }));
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
  if (!signedConfirmationDialog || typeof signedConfirmationDialog.showModal !== "function") {
    return Promise.resolve(window.confirm(["Confirm signed call?", details.warningText].filter(Boolean).join("\n")));
  }

  const rows = [
    ["Environment", details.environment],
    ["Authority", details.authority],
    ["Contract", details.contract],
    ["Address", details.contractAddress],
    ["Action", details.action],
    ["Entrypoint", details.entrypoint],
  ];
  if (details.gasLimit !== undefined && details.gasLimit !== null) {
    rows.push(["Gas Limit", details.gasLimit]);
  }
  if (details.requestPath) {
    rows.push(["Request Path", details.requestPath]);
  }
  renderConfirmationDetails(rows);

  confirmationPayload.textContent = prettyJson(sanitizeJsonForDisplay(details.payload ?? {}));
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

function collectGenericPayloadWarnings(payload) {
  const blankStrings = [];
  const nullValues = [];
  const zeroNumbers = [];

  function visit(value, path) {
    const label = path || "payload";
    if (value === null) {
      nullValues.push(label);
      return;
    }
    if (typeof value === "string") {
      if (value.trim() === "") {
        blankStrings.push(label);
      } else if (value === "0") {
        zeroNumbers.push(label);
      }
      return;
    }
    if (typeof value === "number") {
      if (Object.is(value, 0)) {
        zeroNumbers.push(label);
      }
      return;
    }
    if (Array.isArray(value)) {
      value.forEach((entry, index) => visit(entry, `${label}[${index}]`));
      return;
    }
    if (value && typeof value === "object") {
      Object.entries(value).forEach(([key, entry]) => visit(entry, path ? `${path}.${key}` : key));
    }
  }

  visit(payload, "");
  const pieces = [];
  if (blankStrings.length) {
    pieces.push(`blank strings: ${blankStrings.slice(0, 6).join(", ")}`);
  }
  if (nullValues.length) {
    pieces.push(`null values: ${nullValues.slice(0, 6).join(", ")}`);
  }
  if (zeroNumbers.length) {
    pieces.push(`zero numeric fields: ${zeroNumbers.slice(0, 6).join(", ")}`);
  }
  return pieces.length
    ? `Review this ABI-shaped payload before signing; it contains ${pieces.join(" | ")}. The console does not block these values because optionality is not encoded in the ABI.`
    : "";
}

function setRequestAndResponsePreview(requestValue, responseValue) {
  requestPreview.textContent = prettyJson(requestValue ?? {});
  responsePreview.textContent = prettyJson(responseValue ?? {});
}

function bridgeContractForEnvironment(environment) {
  return (environment?.contracts || []).find((contract) => contract.contract_key === BRIDGE_CONTRACT_KEY) || null;
}

function selectedEnvironment() {
  return state.environments.find((environment) => environment.name === environmentSelect.value) || null;
}

function selectedContract() {
  return state.filteredContracts.find((contract) => contract.contract_key === contractSelect.value) || null;
}

function selectedEntrypoint() {
  return (state.currentContract?.entrypoints || []).find((entrypoint) => entrypoint.name === entrypointSelect.value) || null;
}

function formatTimestamp(value) {
  const date = new Date(value);
  return Number.isNaN(date.getTime()) ? "-" : date.toLocaleString();
}

function inferDefaultValue(typeName) {
  const type = String(typeName || "").toLowerCase();
  if (!type) {
    return "";
  }
  if (["int", "quantity", "decimal"].includes(type)) {
    return "0";
  }
  if (type.includes("bool")) {
    return false;
  }
  if (type.includes("list<") || type.endsWith("[]")) {
    return [];
  }
  if (type.includes("map<")) {
    return {};
  }
  return "";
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
  try {
    return BigInt(trimmed).toString();
  } catch (_error) {
    return null;
  }
}

function integerArgumentAtLeast(value, minimum) {
  return value !== null && BigInt(value) >= BigInt(minimum);
}

function canonicalQuantityArgument(value) {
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
  if (!match || match[1] === "-") {
    return null;
  }
  const integer = BigInt(match[2]).toString();
  const fraction = (match[3] || "").replace(/0+$/, "");
  return `${integer}${fraction ? `.${fraction}` : ""}`;
}

function isPositiveQuantityArgument(value) {
  return value !== null && value !== "0";
}

function buildPayloadTemplate(entrypoint) {
  const params = entrypoint?.params || [];
  if (!params.length) {
    return null;
  }

  return Object.fromEntries(
    params.map((param) => [param.name, inferDefaultValue(param.type_name)])
  );
}

function normalizeHexIdentifier(value) {
  return String(value || "")
    .trim()
    .toLowerCase()
    .replace(/^0x/, "");
}

function truncateText(value, maxLength = 96) {
  const normalized = String(value ?? "");
  return normalized.length <= maxLength ? normalized : `${normalized.slice(0, maxLength - 3)}...`;
}

function summarizeJsonValue(value, depth = 0) {
  if (value == null || typeof value === "number" || typeof value === "boolean") {
    return value;
  }
  if (typeof value === "string") {
    return truncateText(value);
  }
  if (Array.isArray(value)) {
    if (depth >= 2) {
      return `[${value.length} item(s)]`;
    }
    return value.slice(0, 4).map((entry) => summarizeJsonValue(entry, depth + 1));
  }
  if (typeof value === "object") {
    if (depth >= 2) {
      return "{...}";
    }
    return Object.fromEntries(
      Object.entries(value)
        .filter(([key]) => !isSensitiveJsonKey(key))
        .slice(0, 8)
        .map(([key, entry]) => [key, summarizeJsonValue(entry, depth + 1)])
    );
  }
  return truncateText(value);
}

function requestEnvironmentName() {
  return state.currentEnvironment?.name || "";
}

function currentAuthority() {
  return authorityInput.value.trim() || state.currentEnvironment?.signer?.authority || "";
}

function readIdentity(environment, authority) {
  return environment?.name && authority
    ? JSON.stringify([environment.name, environment.chain_fingerprint?.chain || "", environment.torii_url, authority])
    : "";
}

function currentReadIdentity() {
  return readIdentity(state.currentEnvironment, currentAuthority());
}

function trackerMatchesCatalog(tracker) {
  // Environment names can be reused for a different deployment after a restart.
  if (!state.catalogReady || !tracker?.scopeKey) return false;
  const environment = state.environments.find((item) => item.name === tracker.environment);
  return tracker.scopeKey === readIdentity(environment, environment?.signer?.authority);
}

function clearInvocationDraft() {
  state.requestHash = null;
  payloadInput.value = "";
  gasLimitInput.value = "";
  contractAddressInput.value = state.currentContract?.contract_address || "";
  bridgeVaultAccountInput.value = "";
  bridgeRecipientInput.value = "";
  bridgeAmountInput.value = "";
  setRequestAndResponsePreview();
}

function clearRemoteReadCaches() {
  state.bridgeSnapshot = null;
  state.bridgeAssetDefinition = null;
  state.sccpCapabilities = null;
  state.sccpRegistry = null;
  state.proofLookup = {
    messageId: "",
    bundle: null,
    messageStatus: null,
  };
  state.remoteTransactionHistory = null;
  bridgeDecimalsInput.value = "";
}

function synchronizeReadIdentity() {
  const nextIdentity = currentReadIdentity();
  if (state.readIdentity === nextIdentity) {
    return nextIdentity;
  }
  if (state.readIdentity !== null) {
    clearInvocationDraft();
    setBanner(requestStatus, "Deployment or authority changed. Review a new request.", "muted");
  }
  state.readIdentity = nextIdentity;
  clearRemoteReadCaches();
  return nextIdentity;
}

function isCurrentReadIdentity(identity) {
  return identity === currentReadIdentity();
}

function isCompleteProxyRead(response, result) {
  return Boolean(response?.ok) && result?.ok === true;
}

function requireCompleteProxyRead(response, result, label) {
  if (isCompleteProxyRead(response, result)) {
    return result;
  }
  throw new Error(
    result?.error
      || result?.response_json?.error
      || result?.response_text
      || `${label} returned an incomplete response.`,
  );
}

function isExplicitRemoteHistoryUnavailable(response, result) {
  if (
    !response?.ok
    || !result
    || typeof result !== "object"
    || Array.isArray(result)
    || result.ok !== false
    || result.available !== false
    || result.supported !== false
    || !Number.isSafeInteger(result.upstream_status)
    || result.upstream_status < 400
    || result.upstream_status > 599
    || typeof result.unsupported_reason !== "string"
    || !result.unsupported_reason.trim()
  ) {
    return false;
  }
  return result.error_code == null || result.error_code === result.unsupported_reason;
}

function validateAssetDefinitionScale(result, selector, chain) {
  const definition = result?.response_json;
  if (!definition || typeof definition !== "object" || Array.isArray(definition)) {
    throw new Error("Asset definition response_json must be an object.");
  }
  const spec = definition.spec;
  if (
    !spec
    || typeof spec !== "object"
    || Array.isArray(spec)
    || Object.keys(spec).length !== 1
    || !Object.prototype.hasOwnProperty.call(spec, "scale")
    || !Number.isInteger(spec.scale)
    || spec.scale < 0
    || spec.scale > 28
  ) {
    throw new Error("Asset definition spec.scale must be the exact JSON integer from 0 through 28.");
  }
  const binding = definition.alias_binding;
  if (selector.includes("#")) {
    if (definition.alias !== selector) {
      throw new Error("Asset definition response is not bound to the requested alias.");
    }
    if (
      !binding
      || typeof binding !== "object"
      || Array.isArray(binding)
      || binding.alias !== selector
      || !["permanent", "leased_active"].includes(binding.status)
    ) {
      throw new Error("Asset definition alias binding is not active for the requested alias.");
    }
  } else if (definition.id !== selector) {
    throw new Error("Asset definition response id does not match the requested selector.");
  }
  if (
    chain === TAIRA_CHAIN_ID
    && (definition.alias === TAIRA_XOR_ALIAS || definition.id === TAIRA_XOR_ASSET_DEFINITION_ID)
    && (
      definition.id !== TAIRA_XOR_ASSET_DEFINITION_ID
      || definition.alias !== TAIRA_XOR_ALIAS
      || binding?.alias !== TAIRA_XOR_ALIAS
      || binding?.status !== "permanent"
      || spec.scale !== TAIRA_XOR_SCALE
    )
  ) {
    throw new Error("Taira XOR must resolve to its exact permanent asset definition with scale 9.");
  }
  return {
    selector,
    id: definition.id,
    alias: definition.alias || null,
    scale: spec.scale,
  };
}

async function resolveBridgeAssetDefinition({ silent = false } = {}) {
  const environment = requestEnvironmentName();
  const selector = bridgeAssetDefinitionInput.value.trim();
  const identity = synchronizeReadIdentity();
  if (!environment || !identity || !selector) {
    if (state.bridgeAssetDefinition?.selector !== selector) {
      state.bridgeAssetDefinition = null;
      bridgeDecimalsInput.value = "";
    }
    return null;
  }

  const cached = state.bridgeAssetDefinition;
  if (cached?.identity === identity && cached.selector === selector) {
    bridgeDecimalsInput.value = String(cached.scale);
    return cached;
  }

  if (cached?.selector !== selector || cached?.identity !== identity) {
    state.bridgeAssetDefinition = null;
    bridgeDecimalsInput.value = "";
  }
  if (!silent) {
    setBanner(bridgeValidationSummary, `Resolving ${selector} from ${environment}...`, "muted");
  }

  const { response, result } = await requestJson(
    `/api/assets/definitions/${encodeURIComponent(selector)}?${new URLSearchParams({ environment }).toString()}`,
  );
  if (!isCurrentReadIdentity(identity) || bridgeAssetDefinitionInput.value.trim() !== selector) {
    return null;
  }
  requireCompleteProxyRead(response, result, "Asset definition lookup");
  const resolution = validateAssetDefinitionScale(result, selector, state.currentEnvironment.chain_fingerprint?.chain);
  state.bridgeAssetDefinition = { ...resolution, identity };
  bridgeDecimalsInput.value = String(resolution.scale);
  renderBridgeActionSummary();
  return state.bridgeAssetDefinition;
}

function queueBridgeAssetDefinitionResolution() {
  if (state.bridgeAssetResolutionTimer) {
    window.clearTimeout(state.bridgeAssetResolutionTimer);
  }
  const selector = bridgeAssetDefinitionInput.value.trim();
  if (state.bridgeAssetDefinition?.selector !== selector) {
    state.bridgeAssetDefinition = null;
    bridgeDecimalsInput.value = "";
  }
  state.bridgeAssetResolutionTimer = window.setTimeout(() => {
    state.bridgeAssetResolutionTimer = null;
    resolveBridgeAssetDefinition({ silent: true }).catch((error) => {
      setBanner(bridgeValidationSummary, `Asset definition lookup failed: ${error.message || error}`, "error");
    });
  }, 200);
}

function bridgeWorkspaceValues() {
  return {
    assetKey: bridgeAssetKeyInput.value.trim(),
    route: bridgeRouteInput.value.trim(),
    transfer: bridgeTransferInput.value.trim(),
    messageId: bridgeMessageIdInput.value.trim(),
    action: bridgeActionSelect.value,
    assetDefinition: bridgeAssetDefinitionInput.value.trim(),
    vaultAccount: bridgeVaultAccountInput.value.trim(),
    recipient: bridgeRecipientInput.value.trim(),
    homeDomain: canonicalIntegerArgument(bridgeHomeDomainInput.value),
    remoteDomain: canonicalIntegerArgument(bridgeRemoteDomainInput.value),
    decimals: state.bridgeAssetDefinition?.identity === currentReadIdentity()
      && state.bridgeAssetDefinition?.selector === bridgeAssetDefinitionInput.value.trim()
      ? String(state.bridgeAssetDefinition.scale)
      : null,
    amount: canonicalQuantityArgument(bridgeAmountInput.value),
  };
}

function bridgeBookmarksForCurrentEnvironment(bucketName) {
  const environment = requestEnvironmentName();
  return (state.local.bridgeBookmarks[bucketName] || []).filter((entry) => entry.environment === environment);
}

function upsertBookmarkForEnvironment(bucketName, value, environment) {
  const trimmed = String(value || "").trim();
  if (!trimmed || !environment) {
    return;
  }
  const bucket = state.local.bridgeBookmarks[bucketName] || [];
  const existingIndex = bucket.findIndex((entry) => entry.environment === environment && entry.value === trimmed);
  const nextEntry = {
    environment,
    value: trimmed,
    savedAtMs: Date.now(),
  };
  if (existingIndex >= 0) {
    bucket.splice(existingIndex, 1);
  }
  bucket.unshift(nextEntry);
  state.local.bridgeBookmarks[bucketName] = bucket.slice(0, 20);
}

function upsertBookmark(bucketName, value) {
  upsertBookmarkForEnvironment(bucketName, value, requestEnvironmentName());
}

function bookmarkCurrentBridgeValues() {
  const values = bridgeWorkspaceValues();
  upsertBookmark("assetKeys", values.assetKey);
  upsertBookmark("routes", values.route);
  upsertBookmark("transfers", values.transfer);
  upsertBookmark("messageIds", values.messageId);
  persistLocalState();
  renderBridgeBookmarks();
}

function rememberProofLookup(messageId, sources) {
  const normalized = normalizeHexIdentifier(messageId);
  const environment = requestEnvironmentName();
  if (!normalized || !environment) {
    return;
  }
  const nextEntry = {
    environment,
    messageId: normalized,
    sources: Array.from(new Set(sources)),
    lookedUpAtMs: Date.now(),
  };
  state.local.proofLookups = [
    nextEntry,
    ...state.local.proofLookups.filter((entry) => !(entry.environment === environment && entry.messageId === normalized)),
  ].slice(0, 20);
  persistLocalState();
  renderProofLookupHistory();
}

function addUniqueValue(target, value) {
  const trimmed = String(value || "").trim();
  if (!trimmed) {
    return;
  }
  if (!target.includes(trimmed)) {
    target.push(trimmed);
  }
}

function extractBridgeBookmarkSnapshot(requestPayload) {
  const snapshot = {
    assetKeys: [],
    routes: [],
    transfers: [],
    messageIds: [],
  };
  if (!requestPayload || typeof requestPayload !== "object") {
    return snapshot;
  }

  const payload = requestPayload.payload;
  if (payload && typeof payload === "object") {
    addUniqueValue(snapshot.assetKeys, payload.asset_key);
    addUniqueValue(snapshot.routes, payload.route);
    addUniqueValue(snapshot.transfers, payload.transfer);
    addUniqueValue(snapshot.messageIds, payload.message_id);
  }

  return snapshot;
}

function buildRequestMetadataSnapshot(requestPayload) {
  if (!requestPayload || typeof requestPayload !== "object") {
    return null;
  }
  return {
    authority: requestPayload.authority || null,
    gasLimit: Number.isFinite(Number(requestPayload.gas_limit)) ? Number(requestPayload.gas_limit) : null,
    topLevelKeys: Object.keys(requestPayload).filter((key) => !isSensitiveJsonKey(key)).slice(0, 12),
    bridgeIds: extractBridgeBookmarkSnapshot(requestPayload),
    preview: summarizeJsonValue(requestPayload),
  };
}

function applyBridgeBookmarksSnapshot(environment, bookmarkSnapshot) {
  if (!environment || !bookmarkSnapshot) {
    return;
  }
  (bookmarkSnapshot.assetKeys || []).forEach((value) => upsertBookmarkForEnvironment("assetKeys", value, environment));
  (bookmarkSnapshot.routes || []).forEach((value) => upsertBookmarkForEnvironment("routes", value, environment));
  (bookmarkSnapshot.transfers || []).forEach((value) => upsertBookmarkForEnvironment("transfers", value, environment));
  (bookmarkSnapshot.messageIds || []).forEach((value) => upsertBookmarkForEnvironment("messageIds", value, environment));
  persistLocalState();
  if (environment === requestEnvironmentName()) {
    renderBridgeBookmarks();
  }
}

function formatBridgeBookmarkSummary(bookmarkSnapshot) {
  if (!bookmarkSnapshot) {
    return null;
  }
  const pieces = [];
  if (bookmarkSnapshot.assetKeys?.length) {
    pieces.push(`asset=${bookmarkSnapshot.assetKeys[0]}`);
  }
  if (bookmarkSnapshot.routes?.length) {
    pieces.push(`route=${bookmarkSnapshot.routes[0]}`);
  }
  if (bookmarkSnapshot.transfers?.length) {
    pieces.push(`transfer=${bookmarkSnapshot.transfers[0]}`);
  }
  if (bookmarkSnapshot.messageIds?.length) {
    pieces.push(`message=${truncateText(bookmarkSnapshot.messageIds[0], 20)}`);
  }
  return pieces.length ? pieces.join(" | ") : null;
}

function trackerStartedAtMs(txHashHex, tracker) {
  if (Number.isFinite(Number(tracker?.trackingStartedAtMs))) {
    return Number(tracker.trackingStartedAtMs);
  }
  const record = findRecentRequestByTxHash(txHashHex);
  if (record?.createdAtMs) {
    return Number(record.createdAtMs);
  }
  return Date.now();
}

function trackerTimeoutAtMs(txHashHex, tracker) {
  if (Number.isFinite(Number(tracker?.timeoutAtMs))) {
    return Number(tracker.timeoutAtMs);
  }
  return trackerStartedAtMs(txHashHex, tracker) + transactionPollTimeoutMs();
}

function selectContractByKey(contractKey) {
  if (!contractKey) {
    return;
  }

  const matching = (state.currentEnvironment?.contracts || []).find((contract) => contract.contract_key === contractKey);
  if (!matching) {
    return;
  }

  const filterTerm = contractFilter.value.trim().toLowerCase();
  const matchesFilter = [matching.contract_key, matching.contract_address, matching.contract_source]
    .filter(Boolean)
    .join(" ")
    .toLowerCase()
    .includes(filterTerm);
  if (!matchesFilter && filterTerm) {
    contractFilter.value = "";
    applyContractFilter();
  }

  contractSelect.value = contractKey;
  state.currentContract = matching;
  renderContractMeta();
  renderEntrypoints();
  state.currentEntrypoint = selectedEntrypoint();
  renderEntrypointMeta();
}

function selectEntrypointByName(entrypointName) {
  if (!entrypointName) {
    return;
  }
  const entrypoint = (state.currentContract?.entrypoints || []).find((item) => item.name === entrypointName);
  if (!entrypoint) {
    return;
  }
  entrypointSelect.value = entrypointName;
  state.currentEntrypoint = entrypoint;
  renderEntrypointMeta();
}

function renderEnvironmentOptions() {
  const preferredEnvironment = state.currentEnvironment?.name || environmentSelect.value;
  environmentSelect.innerHTML = "";
  for (const environment of state.environments) {
    const option = document.createElement("option");
    option.value = environment.name;
    option.textContent = `${environment.name} (${environment.contracts.length})`;
    environmentSelect.append(option);
  }
  if (preferredEnvironment && state.environments.some((environment) => environment.name === preferredEnvironment)) {
    environmentSelect.value = preferredEnvironment;
  } else if (state.environments.length) {
    environmentSelect.value = state.environments[0].name;
  }
}

function renderEnvironmentSummary() {
  const environment = state.currentEnvironment;
  if (!environment) {
    setBanner(environmentSummary, "No deployment environments were found under deployments/.", "error");
    return;
  }

  const signer = environment.signer || {};
  const mutationPolicy = environment.mutation_policy || {};
  const mutationState = mutationPolicy.allowed ? "enabled" : "disabled";
  const pieces = [
    `Torii: ${environment.torii_url || "unconfigured"} (${environment.torii_url_source || "none"})`,
    `Chain: ${environment.chain_fingerprint?.chain || "unknown"}`,
    `Signer: ${signer.configured ? `configured (${signer.source || "unknown"})` : "not configured"}`,
    `Calls: ${signer.call_enabled ? "enabled" : "disabled"}`,
    `Mutations: ${mutationState} (${mutationPolicy.name || "unknown"})`,
  ];
  const warnings = [...(signer.warnings || [])];
  if (!mutationPolicy.allowed && mutationPolicy.reason) {
    warnings.push(mutationPolicy.reason);
  }
  const kind = warnings.length ? "warning" : "muted";
  const text = `${pieces.join(" | ")}${warnings.length ? ` | ${warnings.join(" | ")}` : ""}`;
  setBanner(environmentSummary, text, kind);
}

function applyContractFilter() {
  const term = contractFilter.value.trim().toLowerCase();
  const contracts = state.currentEnvironment?.contracts || [];
  state.currentContracts = contracts;
  state.filteredContracts = contracts.filter((contract) => {
    const haystack = [
      contract.contract_key,
      contract.contract_address,
      contract.contract_source,
    ]
      .filter(Boolean)
      .join(" ")
      .toLowerCase();
    return haystack.includes(term);
  });

  contractSelect.innerHTML = "";
  for (const contract of state.filteredContracts) {
    const option = document.createElement("option");
    option.value = contract.contract_key;
    option.textContent = `${contract.contract_key}  ${contract.contract_address || ""}`;
    contractSelect.append(option);
  }

  if (state.filteredContracts.length) {
    const currentKey = state.currentContract?.contract_key;
    const stillPresent = state.filteredContracts.some((contract) => contract.contract_key === currentKey);
    contractSelect.value = stillPresent ? currentKey : state.filteredContracts[0].contract_key;
  }
}

function renderContractMeta() {
  const contract = state.currentContract;
  contractAddressDisplay.textContent = contract?.contract_address || "-";
  contractDataspaceDisplay.textContent =
    contract?.dataspace_alias && contract?.dataspace_id
      ? `${contract.dataspace_alias} (${contract.dataspace_id})`
      : "-";
  contractDeployNonceDisplay.textContent = contract?.deploy_nonce ?? "-";
  contractVerificationDisplay.textContent = contract?.verification || "-";
  contractSourceDisplay.textContent = contract?.contract_source || "-";
  contractManifestDisplay.textContent = contract?.manifest_path || "-";
  contractAddressInput.value = contract?.contract_address || "";
  stage.setContract(contract?.contract_key);
}

function renderEntrypoints() {
  entrypointSelect.innerHTML = "";
  const entrypoints = state.currentContract?.entrypoints || [];
  for (const entrypoint of entrypoints) {
    const option = document.createElement("option");
    option.value = entrypoint.name;
    const permission = entrypoint.permission ? ` · ${entrypoint.permission}` : "";
    option.textContent = `[${entrypoint.kind}] ${entrypoint.name}${permission}`;
    entrypointSelect.append(option);
  }
  if (entrypoints.length) {
    const currentName = state.currentEntrypoint?.name;
    const stillPresent = entrypoints.some((entrypoint) => entrypoint.name === currentName);
    entrypointSelect.value = stillPresent ? currentName : entrypoints[0].name;
  }
}

function signedCallBlocker() {
  const environment = state.currentEnvironment;
  if (!state.catalogReady) return "Refresh the deployment catalog successfully before signing.";
  if (environment?.signer?.call_enabled !== true) return "No signer is configured for this environment.";
  if (!currentAuthority() || currentAuthority() !== environment.signer.authority) {
    return "Authority must match the configured signer.";
  }
  if (environment.mutation_policy?.allowed !== true) {
    return environment.mutation_policy?.reason || "Signed mutations are disabled for this environment.";
  }
  if (!gasLimitInput.validity.valid) return "Gas limit must be a positive integer up to 50000000, or blank for automatic.";
  return "";
}

function renderEntrypointMeta() {
  const entrypoint = state.currentEntrypoint;
  if (!entrypoint) {
    modeDisplay.value = "";
    setBanner(entrypointSummary, "No entrypoint selected.", "muted");
    runRequestButton.disabled = true;
    runRequestButton.textContent = "Run Request";
    return;
  }

  const params = entrypoint.params || [];
  const paramText = params.length
    ? params.map((param) => `${param.name}: ${param.type_name}`).join(", ")
    : "no payload params";
  const returnText = entrypoint.return_type || "void";
  const permission = entrypoint.permission ? ` | permission: ${entrypoint.permission}` : "";
  const mode = entrypoint.kind === "View" ? "view" : "call";

  setBanner(
    entrypointSummary,
    `${entrypoint.kind} | params: ${paramText} | returns: ${returnText}${permission}`,
    "muted"
  );

  modeDisplay.value = mode;
  const disabledReason = mode === "call" && signedCallBlocker();
  if (disabledReason) {
    runRequestButton.disabled = true;
    runRequestButton.textContent = "Call Disabled";
    setBanner(
      entrypointSummary,
      `${entrypoint.kind} | params: ${paramText} | returns: ${returnText}${permission} | ${disabledReason}`,
      "warning"
    );
    return;
  }

  runRequestButton.disabled = Boolean(state.activeRequest);
  runRequestButton.textContent = mode === "view" ? "Run View" : "Run Call";
}

function renderSelectFromEntries(selectElement, entries, placeholder) {
  selectElement.innerHTML = "";
  const placeholderOption = document.createElement("option");
  placeholderOption.value = "";
  placeholderOption.textContent = placeholder;
  selectElement.append(placeholderOption);
  for (const entry of entries) {
    const option = document.createElement("option");
    option.value = entry.value;
    option.textContent = `${entry.value} · ${formatTimestamp(entry.savedAtMs || entry.lookedUpAtMs)}`;
    selectElement.append(option);
  }
}

function renderBridgeBookmarks() {
  renderSelectFromEntries(bookmarkAssetKeySelect, bridgeBookmarksForCurrentEnvironment("assetKeys"), "Saved asset keys");
  renderSelectFromEntries(bookmarkRouteSelect, bridgeBookmarksForCurrentEnvironment("routes"), "Saved routes");
  renderSelectFromEntries(bookmarkTransferSelect, bridgeBookmarksForCurrentEnvironment("transfers"), "Saved transfer ids");
  renderSelectFromEntries(bookmarkMessageIdSelect, bridgeBookmarksForCurrentEnvironment("messageIds"), "Saved message ids");
}

function renderProofLookupHistory() {
  const environment = requestEnvironmentName();
  const entries = state.local.proofLookups.filter((entry) => entry.environment === environment);
  renderSelectFromEntries(recentProofLookupSelect, entries.map((entry) => ({
    value: entry.messageId,
    savedAtMs: entry.lookedUpAtMs,
  })), "Recent proof lookups");
}

const sccpNetworks = new Map([
  ["ethereum_mainnet", { domain: 1, codec: "evm_hex", routeId: "taira_eth_xor" }],
  ["bsc_mainnet", { domain: 2, codec: "evm_hex", routeId: "taira_bsc_xor" }],
  ["ton_mainnet", { domain: 4, codec: "ton_raw", routeId: "taira_ton_xor" }],
  ["ton_testnet", { domain: 6, codec: "ton_raw", routeId: "taira_ton_testnet_xor" }],
]);

function counterpartyCapabilities() {
  const registry = state.sccpRegistry?.response_json || [];
  return registry.map((route) => {
    const chain = route.network.network;
    const profile = sccpNetworks.get(chain);
    return {
      chain,
      domain: profile.domain,
      counterparty_account_codec_key: profile.codec,
      routes: Object.values(route.revisions),
    };
  });
}

function sccpCounterpartyForDomain(domain) {
  return counterpartyCapabilities().find((entry) => Number(entry.domain) === Number(domain)) || null;
}

function sccpCounterpartyCodecKeyForDomain(domain) {
  return sccpCounterpartyForDomain(domain)?.counterparty_account_codec_key || null;
}

function deriveRouteRemoteDomain(snapshot, route) {
  if (!route || snapshot?.requested_keys?.route !== route) {
    return null;
  }
  const mirror = snapshot.views?.find((view) => view.entrypoint === "mirror_route");
  const response = mirror?.response_json;
  const tuple = response?.result;
  const address = bridgeContractForEnvironment(state.currentEnvironment)?.contract_address;
  if (!address || snapshot.contract?.contract_address !== address
      || mirror?.ok !== true || mirror.payload?.route !== route
      || response?.ok !== true || response.entrypoint !== "mirror_route" || response.contract_address !== address
      || !Array.isArray(tuple) || tuple.length !== 4
      || !tuple.every((field) => typeof field === "string" && /^(0|[1-9]\d*)$/.test(field))
      || tuple[0] !== "1" || tuple[1] === "0") {
    return null;
  }
  return tuple[1];
}

function validateRecipientForCodec(value, codecKey) {
  const recipient = String(value || "").trim();
  if (!recipient) {
    return "Recipient is required.";
  }
  switch (codecKey) {
    case "text_utf8":
      return null;
    case "evm_hex":
      return /^0x(?!0{40}$)[0-9a-fA-F]{40}$/.test(recipient)
        ? null
        : "Recipient must be a nonzero 0x-prefixed 20-byte hex address for the selected EVM lane.";
    case "ton_raw":
      return /^0:(?!0{64}$)[0-9a-fA-F]{64}$/.test(recipient)
        ? null
        : "Use TON workchain 0 and a nonzero 64-digit hex account ID (0:account_hex).";
    default:
      return null;
  }
}

function validateBridgeAction() {
  const values = bridgeWorkspaceValues();
  const authority = currentAuthority();
  const errors = [];
  const warnings = [];
  let counterparty = null;

  switch (values.action) {
    case "register_bridge_asset":
      if (!values.assetKey) errors.push("Asset Key is required for register_bridge_asset.");
      if (!values.assetDefinition) errors.push("Asset Definition is required for register_bridge_asset.");
      if (!integerArgumentAtLeast(values.homeDomain, 0)) errors.push("Home Domain must be a canonical non-negative integer string.");
      if (
        !state.bridgeAssetDefinition
        || state.bridgeAssetDefinition.identity !== currentReadIdentity()
        || state.bridgeAssetDefinition.selector !== values.assetDefinition
        || values.decimals !== String(state.bridgeAssetDefinition.scale)
      ) {
        errors.push("Resolve the current Asset Definition before registering its exact scale.");
      }
      break;
    case "bind_asset_vault":
      if (!values.assetKey) errors.push("Asset Key is required for bind_asset_vault.");
      if (!(values.vaultAccount || authority)) errors.push("Vault Account or Authority is required for bind_asset_vault.");
      break;
    case "activate_route":
    case "activate_route_governed":
      if (!values.route) errors.push("Route is required for activate_route.");
      if (!values.assetKey) errors.push("Asset Key is required for activate_route.");
      if (values.action === "activate_route_governed" && !values.messageId) {
        errors.push("Inbound Message Id is required for activate_route_governed.");
      }
      if (!integerArgumentAtLeast(values.remoteDomain, 1)) {
        errors.push("Remote Domain must be a canonical positive integer string for route activation.");
      }
      counterparty = sccpCounterpartyForDomain(values.remoteDomain);
      break;
    case "pause_route":
    case "resume_route":
      if (!values.route) errors.push(`Route is required for ${values.action}.`);
      break;
    case "lock_to_remote": {
      if (!values.route) errors.push("Route is required for lock_to_remote.");
      if (!values.transfer) errors.push("Transfer Id is required for lock_to_remote.");
      if (!isPositiveQuantityArgument(values.amount)) {
        errors.push("Amount must be a canonical positive quantity string for lock_to_remote.");
      }
      const inspectedDomain = deriveRouteRemoteDomain(state.bridgeSnapshot, values.route);
      const enteredDomain = integerArgumentAtLeast(values.remoteDomain, 1) ? values.remoteDomain : null;
      if (inspectedDomain && enteredDomain && inspectedDomain !== enteredDomain) {
        errors.push(`Remote Domain must match the inspected route domain ${inspectedDomain}.`);
      }
      const remoteDomain = inspectedDomain || enteredDomain;
      if (!remoteDomain) {
        warnings.push("Remote Domain is unknown; recipient validation will be skipped until SCCP discovery or a bridge snapshot resolves the route.");
      } else {
        counterparty = sccpCounterpartyForDomain(remoteDomain);
      }
      if (counterparty) {
        const recipientError = validateRecipientForCodec(values.recipient, counterparty.counterparty_account_codec_key);
        if (recipientError) {
          errors.push(recipientError);
        }
      } else if (!values.recipient) {
        errors.push("Recipient is required for lock_to_remote.");
      }
      break;
    }
    case "finalize_inbound":
      if (!values.route) errors.push("Route is required for finalize_inbound.");
      if (!values.messageId) errors.push("Inbound Message Id is required for finalize_inbound.");
      if (!isPositiveQuantityArgument(values.amount)) {
        errors.push("Amount must be a canonical positive quantity string for finalize_inbound.");
      }
      if (!(values.recipient || authority)) errors.push("Recipient or Authority is required for finalize_inbound.");
      break;
    default:
      warnings.push("Select a supported bridge action.");
  }

  if (values.action !== "lock_to_remote" && integerArgumentAtLeast(values.remoteDomain, 1) && !counterparty) {
    counterparty = sccpCounterpartyForDomain(values.remoteDomain);
  }

  return { values, authority, errors, warnings, counterparty };
}

/** Draw the governed routes as they are in the registry. Only an active route carries traffic. */
function renderLanes(chosen) {
  stage.setLanes(counterpartyCapabilities().map(({ chain, domain, routes }) => ({
    chain,
    domain,
    active: routes.some((route) => route.activation?.activation === "bidirectional"),
  })), chosen?.domain ?? null);
}

function renderBridgeActionSummary() {
  const { values, warnings, counterparty } = validateBridgeAction();
  renderLanes(counterparty);
  const summaries = {
    register_bridge_asset: "register_bridge_asset derives Decimals from the current Asset Definition; registrant is the current authority.",
    bind_asset_vault: "bind_asset_vault binds Asset Key to Vault Account in a separate mutation.",
    activate_route: "activate_route uses Route, Asset Key, and Remote Domain after the asset vault is bound.",
    activate_route_governed: "activate_route_governed uses Inbound Message Id, Route, Asset Key, and Remote Domain.",
    pause_route: "pause_route only needs Route.",
    resume_route: "resume_route only needs Route.",
    lock_to_remote: "lock_to_remote uses Route, Transfer Id, Recipient, Amount, and current Authority as sender.",
    finalize_inbound: "finalize_inbound uses Route, Inbound Message Id, Recipient, and Amount.",
  };
  setBanner(bridgeActionSummary, summaries[values.action] || "Select a bridge action.", "muted");
  if (counterparty) {
    setBanner(
      bridgeValidationSummary,
      `Selected lane: ${counterparty.chain} / domain ${counterparty.domain} / recipient codec ${counterparty.counterparty_account_codec_key}${warnings.length ? ` | ${warnings.join(" | ")}` : ""}`,
      warnings.length ? "warning" : "success"
    );
    return;
  }
  setBanner(
    bridgeValidationSummary,
    warnings.length ? warnings.join(" | ") : "Recipient validation is inactive until a counterparty lane is selected or discovered.",
    warnings.length ? "warning" : "muted"
  );
}

function renderBridgeWorkspace() {
  const environment = state.currentEnvironment;
  const bridgeContract = bridgeContractForEnvironment(environment);
  const authority = currentAuthority();

  renderBridgeBookmarks();
  renderBridgeActionSummary();

  if (!environment) {
    setBanner(bridgeSummary, "Select an environment to inspect bridge state.", "muted");
    selectBridgeContractButton.disabled = true;
    refreshBridgeSnapshotButton.disabled = true;
    buildBridgeRequestButton.disabled = true;
    bookmarkCurrentBridgeButton.disabled = true;
    clearBridgeBookmarksButton.disabled = true;
    bridgeTemplateButtons.forEach((button) => {
      button.disabled = true;
    });
    return;
  }

  if (!bridgeContract) {
    setBanner(bridgeSummary, "This environment has no deployed bridge.sccp_bridge contract.", "warning");
    selectBridgeContractButton.disabled = true;
    refreshBridgeSnapshotButton.disabled = true;
    buildBridgeRequestButton.disabled = true;
    bookmarkCurrentBridgeButton.disabled = true;
    clearBridgeBookmarksButton.disabled = false;
    bridgeTemplateButtons.forEach((button) => {
      button.disabled = true;
    });
    bridgeSnapshotPreview.textContent = prettyJson({});
    return;
  }

  if (!bridgeVaultAccountInput.value.trim() && authority) {
    bridgeVaultAccountInput.value = authority;
  }

  const pieces = [
    `Bridge: ${bridgeContract.contract_address}`,
    `Authority: ${authority || "not set"}`,
    `Calls: ${environment.signer?.call_enabled ? "enabled" : "disabled"}`,
    `Mutations: ${environment.mutation_policy?.allowed ? "enabled" : "disabled"}`,
  ];
  const warnings = [];
  if (!authority) {
    warnings.push("bridge snapshot requests need an authority");
  }
  if (!environment.mutation_policy?.allowed && environment.mutation_policy?.reason) {
    warnings.push(environment.mutation_policy.reason);
  }
  const kind = warnings.length ? "warning" : "muted";
  setBanner(bridgeSummary, `${pieces.join(" | ")}${warnings.length ? ` | ${warnings.join(" | ")}` : ""}`, kind);
  selectBridgeContractButton.disabled = false;
  refreshBridgeSnapshotButton.disabled = false;
  buildBridgeRequestButton.disabled = false;
  bookmarkCurrentBridgeButton.disabled = false;
  clearBridgeBookmarksButton.disabled = false;
  bridgeTemplateButtons.forEach((button) => {
    button.disabled = false;
  });
}

function renderSelectionState() {
  state.currentEnvironment = selectedEnvironment();
  renderEnvironmentSummary();

  applyContractFilter();
  state.currentContract = selectedContract();
  renderContractMeta();

  renderEntrypoints();
  state.currentEntrypoint = selectedEntrypoint();

  authorityInput.value = authorityInput.value || state.currentEnvironment?.signer?.authority || "";
  synchronizeReadIdentity();
  renderEntrypointMeta();
  renderBridgeWorkspace();
  renderProofLookupHistory();
  renderTransactionTracker();
}

function fillPayloadTemplate() {
  const template = buildPayloadTemplate(state.currentEntrypoint);
  payloadInput.value = template ? prettyJson(template) : "";
}

function parseJsonInput(element, label) {
  const raw = element.value.trim();
  if (!raw) {
    return null;
  }
  try {
    return JSON.parse(raw);
  } catch (error) {
    throw new Error(`${label} must be valid JSON: ${error.message}`);
  }
}

// Match the proxy's manifest rules. Bare JSON numbers may already have lost
// digits in JSON.parse, so never turn them into strings for confirmation.
const MANIFEST_NUMERIC_ARGUMENTS = new Map([
  ["int", /^(?:0|-?[1-9]\d*)$/],
  ["quantity", /^(?:0|[1-9]\d*)(?:\.\d*[1-9])?$/],
  ["decimal", /^-?(?:0|[1-9]\d*)(?:\.\d*[1-9])?$/],
]);

const MANIFEST_MANTISSA_LIMIT = 1n << 511n;
// Allow room for the sign and decimal point before bounded BigInt conversion.
const MAX_MANIFEST_NUMBER_LENGTH = MANIFEST_MANTISSA_LIMIT.toString().length + 2;

function fitsManifestMantissa(value) {
  if (value.length > MAX_MANIFEST_NUMBER_LENGTH) return false;
  const mantissa = BigInt(value.replace(".", ""));
  return mantissa >= -MANIFEST_MANTISSA_LIMIT && mantissa < MANIFEST_MANTISSA_LIMIT;
}

function validateManifestPayload(payload, contractAddress, entrypointName) {
  if (payload === null) return;
  if (typeof payload !== "object" || Array.isArray(payload)) {
    throw new Error("Payload JSON must be an object.");
  }
  const contract = state.currentEnvironment?.contracts?.find((item) => item.contract_address === contractAddress);
  const entrypoint = contract?.entrypoints?.find((item) => item.name === entrypointName);
  for (const { name, type_name: type } of entrypoint?.params || []) {
    const pattern = MANIFEST_NUMERIC_ARGUMENTS.get(type);
    if (!pattern || !Object.prototype.hasOwnProperty.call(payload, name)) continue;
    const value = payload[name];
    if (typeof value !== "string" || value === "-0" || !pattern.test(value)) {
      throw new Error(`payload.${name} for manifest type ${type} must be an exact canonical JSON string.`);
    }
    const point = value.indexOf(".");
    if (point !== -1 && value.length - point - 1 > 28) {
      throw new Error(`payload.${name} must have at most 28 fractional digits.`);
    }
    if (!fitsManifestMantissa(value)) {
      throw new Error(`payload.${name} exceeds the signed 512-bit mantissa range.`);
    }
  }
}

function automaticGasLimit() {
  if (state.currentEntrypoint?.kind !== "View") return "auto";
  // The router loads the entire pool artifact before it can quote the swap.
  if (state.currentContract?.contract_key === "dlmm.dlmm_router" && state.currentEntrypoint.name === "quote_direct") {
    return NESTED_VIEW_GAS_LIMIT;
  }
  return DEFAULT_GAS_LIMIT;
}

function currentRequestPreview() {
  const payload = parseJsonInput(payloadInput, "Payload JSON");
  const contractAddress = contractAddressInput.value.trim();
  const entrypoint = state.currentEntrypoint?.name;
  validateManifestPayload(payload, contractAddress, entrypoint);
  return {
    environment: requestEnvironmentName(),
    contract_address: contractAddress,
    entrypoint,
    authority: authorityInput.value.trim() || undefined,
    gas_limit: gasLimitInput.value ? Number(gasLimitInput.value) : automaticGasLimit(),
    payload,
  };
}

function bridgeTemplatePayload(templateName) {
  const values = bridgeWorkspaceValues();
  const authority = currentAuthority();
  switch (templateName) {
    case "register_bridge_asset":
      return {
        entrypoint: "register_bridge_asset",
        payload: {
          asset_key: values.assetKey,
          asset: values.assetDefinition,
          home_domain: "0",
          decimals: values.decimals,
        },
      };
    case "bind_asset_vault":
      return {
        entrypoint: "bind_asset_vault",
        payload: {
          asset_key: values.assetKey,
          vault_account: authority,
        },
      };
    case "activate_route":
      return {
        entrypoint: "activate_route",
        payload: {
          route: values.route,
          asset_key: values.assetKey,
          remote_domain: "0",
        },
      };
    case "activate_route_governed":
      return {
        entrypoint: "activate_route_governed",
        payload: {
          message_id: values.messageId,
          route: values.route,
          asset_key: values.assetKey,
          remote_domain: "0",
        },
      };
    case "pause_route":
      return {
        entrypoint: "pause_route",
        payload: {
          route: values.route,
        },
      };
    case "resume_route":
      return {
        entrypoint: "resume_route",
        payload: {
          route: values.route,
        },
      };
    case "lock_to_remote":
      return {
        entrypoint: "lock_to_remote",
        payload: {
          route: values.route,
          transfer: values.transfer,
          recipient: "",
          amount: "0",
        },
      };
    case "finalize_inbound":
      return {
        entrypoint: "finalize_inbound",
        payload: {
          route: values.route,
          message_id: values.messageId,
          recipient: authority,
          amount: "0",
        },
      };
    default:
      return null;
  }
}

function buildBridgeAction(templateName) {
  const { values, authority } = validateBridgeAction();
  switch (templateName) {
    case "register_bridge_asset":
      return {
        entrypoint: "register_bridge_asset",
        payload: {
          asset_key: values.assetKey,
          asset: values.assetDefinition,
          home_domain: values.homeDomain,
          decimals: values.decimals,
        },
      };
    case "bind_asset_vault":
      return {
        entrypoint: "bind_asset_vault",
        payload: {
          asset_key: values.assetKey,
          vault_account: values.vaultAccount || authority,
        },
      };
    case "activate_route":
      return {
        entrypoint: "activate_route",
        payload: {
          route: values.route,
          asset_key: values.assetKey,
          remote_domain: values.remoteDomain,
        },
      };
    case "activate_route_governed":
      return {
        entrypoint: "activate_route_governed",
        payload: {
          message_id: values.messageId,
          route: values.route,
          asset_key: values.assetKey,
          remote_domain: values.remoteDomain,
        },
      };
    case "pause_route":
      return {
        entrypoint: "pause_route",
        payload: {
          route: values.route,
        },
      };
    case "resume_route":
      return {
        entrypoint: "resume_route",
        payload: {
          route: values.route,
        },
      };
    case "lock_to_remote":
      return {
        entrypoint: "lock_to_remote",
        payload: {
          route: values.route,
          transfer: values.transfer,
          recipient: values.recipient,
          amount: values.amount,
        },
      };
    case "finalize_inbound":
      return {
        entrypoint: "finalize_inbound",
        payload: {
          route: values.route,
          message_id: values.messageId,
          recipient: values.recipient || authority,
          amount: values.amount,
        },
      };
    default:
      return null;
  }
}

/** The request form is far from the bridge tools. Bring it into view once something is loaded into it. */
function showInvocation() {
  stage.moveTo(document.querySelector("#invocation"));
}

function applyBridgeTemplate(templateName) {
  const bridgeContract = bridgeContractForEnvironment(state.currentEnvironment);
  if (!bridgeContract) {
    setBanner(bridgeSummary, "No bridge contract is deployed in the selected environment.", "error");
    return;
  }

  const template = bridgeTemplatePayload(templateName);
  if (!template) {
    return;
  }

  selectContractByKey(BRIDGE_CONTRACT_KEY);
  selectEntrypointByName(template.entrypoint);
  contractAddressInput.value = bridgeContract.contract_address || "";
  payloadInput.value = prettyJson(template.payload);
  if (!authorityInput.value.trim() && state.currentEnvironment?.signer?.authority) {
    authorityInput.value = state.currentEnvironment.signer.authority;
  }
  setBanner(
    bridgeSummary,
    `Bridge template loaded for ${template.entrypoint}. Complete any blank fields, then run the request.`,
    "success"
  );
  showInvocation();
}

async function buildBridgeRequestFromForm() {
  const bridgeContract = bridgeContractForEnvironment(state.currentEnvironment);
  if (!bridgeContract) {
    setBanner(bridgeSummary, "No bridge contract is deployed in the selected environment.", "error");
    return;
  }

  if (bridgeActionSelect.value === "register_bridge_asset") {
    try {
      await resolveBridgeAssetDefinition();
    } catch (error) {
      setBanner(bridgeValidationSummary, `Asset definition lookup failed: ${error.message || error}`, "error");
      return;
    }
  }
  const validation = validateBridgeAction();
  if (validation.errors.length) {
    setBanner(bridgeValidationSummary, validation.errors.join(" | "), "error");
    return;
  }
  if (validation.warnings.length) {
    setBanner(bridgeValidationSummary, validation.warnings.join(" | "), "warning");
  }

  const action = buildBridgeAction(bridgeActionSelect.value);
  if (!action) {
    setBanner(bridgeSummary, "Select a supported bridge action before building a request.", "error");
    return;
  }

  selectContractByKey(BRIDGE_CONTRACT_KEY);
  selectEntrypointByName(action.entrypoint);
  contractAddressInput.value = bridgeContract.contract_address || "";
  payloadInput.value = prettyJson(action.payload);
  if (!authorityInput.value.trim() && state.currentEnvironment?.signer?.authority) {
    authorityInput.value = state.currentEnvironment.signer.authority;
  }
  setBanner(
    bridgeSummary,
    `Built ${action.entrypoint} from the bridge action form and loaded it into the invocation panel.`,
    "success"
  );
  showInvocation();
}

async function requestJson(url, options = {}) {
  const response = await fetch(url, options);
  const text = await response.text();
  if (!text) {
    return { response, result: {} };
  }
  try {
    return { response, result: JSON.parse(text) };
  } catch (error) {
    return {
      response,
      result: {
        ok: false,
        error: `Invalid JSON response: ${error.message}`,
        response_text: text,
      },
    };
  }
}

function recordRecentRequest(record) {
  state.local.recentRequests = [
    record,
    ...state.local.recentRequests.filter((entry) => entry.id !== record.id),
  ].filter((entry, index) => {
    // Never remove the only way to recheck a transaction that may still apply.
    const tracker = state.local.transactionStatuses[entry.txHashHex];
    return index < 30 || entry.awaitingHash || (tracker && (!tracker.terminal || tracker.timedOut));
  });
  persistLocalState();
  renderTransactionTracker();
}

function updateTrackedStatus(txHashHex, patch) {
  const current = state.local.transactionStatuses[txHashHex] || {};
  state.local.transactionStatuses[txHashHex] = {
    ...current,
    ...patch,
    txHashHex,
  };
  persistLocalState();
  renderTransactionTracker();
  if (state.requestHash === txHashHex) {
    const tracker = state.local.transactionStatuses[txHashHex];
    if (tracker.statusKind === "Applied") {
      setBanner(requestStatus, `Call applied in block ${tracker.statusPayload.status_block_height}. Transaction ${txHashHex}`, "success");
    } else if (FAILURE_STATUSES.has(tracker.statusKind)) {
      setBanner(requestStatus, `Call ${tracker.statusKind.toLowerCase()}. Transaction ${txHashHex}`, "error");
    } else {
      const message = tracker.attempted ? "Submission unconfirmed." : "Call submitted.";
      const hint = tracker.timedOut || tracker.lastError
        ? "Check status in Transaction Tracker before sending again."
        : "Waiting for global confirmation.";
      setBanner(requestStatus, `${message} ${hint} Transaction ${txHashHex}`, "warning");
    }
  }
}

function statusKindFromTracker(tracker) {
  return tracker?.statusKind || null;
}

function statusKindFromResponse(response, result, txHashHex) {
  if (response.ok && result?.upstream_status === 404 && result.status_kind === "NotFound" && result.status_scope === "global") {
    return "NotFound";
  }
  const dto = result?.response_json;
  const kind = result?.status_kind;
  if (!isCompleteProxyRead(response, result) || result.incomplete || result.upstream_status !== 200
      || result.status_scope !== "global" || dto?.scope !== "global" || dto.hash !== txHashHex
      || dto.status?.kind !== kind || dto.resolved_from !== result.status_resolved_from
      || !["Queued", "Approved", "Committed", "Applied", "Rejected", "Expired"].includes(kind)) {
    throw new Error("Could not verify a matching global status for this transaction.");
  }
  if (kind === "Applied" && (dto.resolved_from !== "state" || !Number.isSafeInteger(result.status_block_height)
      || result.status_block_height <= 0 || dto.status.block_height !== result.status_block_height)) {
    return "Confirming";
  }
  return kind;
}

function statusPillKind(statusKind) {
  if (statusKind === "Applied") {
    return "success";
  }
  if (FAILURE_STATUSES.has(statusKind)) {
    return "error";
  }
  return "warning";
}

function findRecentRequestByTxHash(txHashHex) {
  return state.local.recentRequests.find((entry) => entry.txHashHex === txHashHex) || null;
}

function stopTransactionPolling(txHashHex) {
  const poll = state.transactionPolls.get(txHashHex);
  if (!poll) return;
  state.transactionPolls.delete(txHashHex);
  window.clearTimeout(poll.deadline);
  window.clearTimeout(poll.next);
  poll.controller.abort();
}

function maybeRefreshBridgeAfterTrackedWrite(tracker) {
  if (!tracker.bridgeRelated || tracker.scopeKey !== currentReadIdentity()) {
    return;
  }
  if (!bridgeContractForEnvironment(state.currentEnvironment)) {
    return;
  }
  refreshBridgeSnapshot({ silent: true }).catch((error) => {
    console.error("bridge snapshot refresh failed", error);
  });
}

async function pollTransactionStatus(txHashHex) {
  const tracker = state.local.transactionStatuses[txHashHex];
  if (!trackerMatchesCatalog(tracker) || tracker.terminal) {
    stopTransactionPolling(txHashHex);
    return;
  }
  if (state.transactionPolls.has(txHashHex)) return;

  const startedAtMs = trackerStartedAtMs(txHashHex, tracker);
  const timeoutAtMs = trackerTimeoutAtMs(txHashHex, tracker);
  const poll = { controller: new AbortController(), deadline: null, next: null };
  const { signal } = poll.controller;
  state.transactionPolls.set(txHashHex, poll);

  // The deadline includes time spent receiving the response body. Aborting
  // this read cannot cancel the submitted call or change its hash.
  const expire = () => {
    if (signal.aborted) return;
    stopTransactionPolling(txHashHex);
    updateTrackedStatus(txHashHex, {
      statusKind: TRANSACTION_TIMEOUT_STATUS,
      trackingStartedAtMs: startedAtMs,
      timeoutAtMs,
      timedOut: true,
      lastUpdatedAtMs: Date.now(),
      terminal: true,
    });
  };
  if (Date.now() >= timeoutAtMs) return expire();
  poll.deadline = window.setTimeout(expire, timeoutAtMs - Date.now());

  const query = new URLSearchParams({
    environment: tracker.environment,
    hash: txHashHex,
    scope: "global",
  });
  const executePoll = async () => {
    if (signal.aborted) return;
    if (Date.now() >= timeoutAtMs) return expire();
    const current = state.local.transactionStatuses[txHashHex];
    if (!trackerMatchesCatalog(current) || current.terminal) {
      stopTransactionPolling(txHashHex);
      return;
    }
    let patch;
    try {
      const { response, result } = await requestJson(`/api/pipeline/transactions/status?${query}`, { signal });
      const statusKind = statusKindFromResponse(response, result, txHashHex);
      patch = {
        statusKind,
        statusPayload: {
          status_block_height: result.status_block_height,
          status_resolved_from: result.status_resolved_from,
        },
        lastError: null,
        terminal: statusKind === "Applied" || FAILURE_STATUSES.has(statusKind),
      };
    } catch (error) {
      patch = { lastError: String(error) };
    }
    // Refreshing the catalog, clearing history or manually checking the
    // same hash retires this entire poll, including any in-flight fetch.
    if (signal.aborted || state.local.transactionStatuses[txHashHex] !== current) return;
    if (Date.now() >= timeoutAtMs) return expire();
    updateTrackedStatus(txHashHex, {
      ...patch,
      trackingStartedAtMs: startedAtMs,
      timeoutAtMs,
      lastUpdatedAtMs: Date.now(),
      attempts: (current.attempts || 0) + 1,
    });
    if (patch.terminal) {
      stopTransactionPolling(txHashHex);
      if (patch.statusKind === "Applied") maybeRefreshBridgeAfterTrackedWrite(current);
      return;
    }
    poll.next = window.setTimeout(() => {
      executePoll().catch(error => console.error("transaction poll failed", error));
    }, transactionPollIntervalMs());
  };

  await executePoll();
}

function enqueueTransactionTracking(record) {
  if (!record.txHashHex) {
    return;
  }
  const startedAtMs = Date.now();
  stopTransactionPolling(record.txHashHex);
  updateTrackedStatus(record.txHashHex, {
    environment: record.environment,
    scopeKey: record.scopeKey,
    actionType: record.actionType,
    bridgeRelated: record.bridgeRelated,
    scope: "global",
    attempted: !record.submitted,
    statusKind: "Confirming",
    statusPayload: null,
    lastError: null,
    timedOut: false,
    trackingStartedAtMs: startedAtMs,
    timeoutAtMs: startedAtMs + transactionPollTimeoutMs(),
    lastUpdatedAtMs: Date.now(),
    attempts: 0,
    terminal: false,
  });
  pollTransactionStatus(record.txHashHex).catch((error) => {
    console.error("transaction poll failed", error);
  });
}

function renderTransactionTracker() {
  const pendingCount = Object.values(state.local.transactionStatuses).filter((entry) => !entry.terminal).length;
  const awaitingHash = state.local.recentRequests.filter((record) => record.awaitingHash).length;
  const remoteStatus = state.remoteTransactionHistory;
  const pieces = [
    `Local signed actions: ${state.local.recentRequests.length}`,
    `Tracked transactions: ${Object.keys(state.local.transactionStatuses).length}`,
    `Pending: ${pendingCount}`,
  ];
  if (awaitingHash) pieces.push(`Without a verified hash: ${awaitingHash}`);
  const timedOutCount = Object.values(state.local.transactionStatuses).filter((entry) => entry.statusKind === TRANSACTION_TIMEOUT_STATUS).length;
  if (timedOutCount) {
    pieces.push(`Timed out: ${timedOutCount}`);
  }
  if (remoteStatus) {
    if (remoteStatus.available) {
      const itemCount = Array.isArray(remoteStatus.response_json?.items) ? remoteStatus.response_json.items.length : 0;
      pieces.push(`Remote history: ${itemCount} item(s)`);
    } else {
      pieces.push(`Remote history unavailable: ${remoteStatus.unsupported_reason || remoteStatus.error_code || remoteStatus.upstream_status}`);
    }
  }
  setBanner(transactionSummary, pieces.join(" | "), remoteStatus && !remoteStatus.available ? "warning" : "muted");

  transactionHistoryList.innerHTML = "";
  if (!state.local.recentRequests.length) {
    const empty = document.createElement("div");
    empty.className = "record-card";
    empty.textContent = "No signed actions have been recorded in this browser yet.";
    transactionHistoryList.append(empty);
  } else {
    for (const record of state.local.recentRequests) {
      const tracker = record.txHashHex ? state.local.transactionStatuses[record.txHashHex] : null;
      const card = document.createElement("div");
      card.className = "record-card";

      const heading = document.createElement("div");
      heading.className = "field-row";
      const title = document.createElement("h4");
      title.textContent = `${record.actionType.replaceAll("_", " ")} · ${record.environment}`;
      const pill = document.createElement("span");
      const dispatching = record === state.activeRequest?.record;
      const statusKind = record.awaitingHash ? (dispatching ? "Submitting" : "Unconfirmed")
        : statusKindFromTracker(tracker) || (record.txHashHex ? "Queued" : record.submitted ? "Prepared" : "Draft");
      pill.className = `status-pill ${statusPillKind(statusKind)}`;
      pill.textContent = statusKind;
      heading.append(title, pill);
      card.append(heading);

      const paused = tracker && (!tracker.terminal || tracker.timedOut) && !trackerMatchesCatalog(tracker);
      const lines = [
        record.contractKey ? `Contract: ${record.contractKey}` : null,
        record.entrypoint ? `Entrypoint: ${record.entrypoint}` : null,
        record.txHashHex ? `${record.submitted ? "tx_hash_hex" : "attempted_tx_hash"}: ${record.txHashHex}` : null,
        record.awaitingHash && !dispatching ? "No verified hash received. Check transaction history before sending again." : null,
        paused ? (tracker.scopeKey
          ? "Status checks paused. Refresh the catalog with the original chain, Torii endpoint and signer."
          : "Deployment identity unavailable. Check this hash on the original network.") : null,
        tracker && !tracker.terminal && !paused ? "Awaiting global confirmation." : null,
        record.requestMetadata?.gasLimit ? `Gas Limit: ${record.requestMetadata.gasLimit}` : null,
        formatBridgeBookmarkSummary(record.requestMetadata?.bridgeIds)
          ? `IDs: ${formatBridgeBookmarkSummary(record.requestMetadata?.bridgeIds)}`
          : null,
        `Saved: ${formatTimestamp(record.createdAtMs)}`,
      ].filter(Boolean);

      const meta = document.createElement("div");
      meta.className = "record-meta";
      for (const lineText of lines) {
        const line = document.createElement("div");
        line.className = "record-line";
        line.textContent = lineText;
        meta.append(line);
      }
      if (tracker?.statusKind === "Applied" && Number.isSafeInteger(tracker.statusPayload?.status_block_height)) {
        const line = document.createElement("div");
        line.className = "record-line";
        line.textContent = `Applied in block: ${tracker.statusPayload.status_block_height}`;
        meta.append(line);
      }
      if (typeof tracker?.statusPayload?.status_resolved_from === "string") {
        const line = document.createElement("div");
        line.className = "record-line";
        line.textContent = `Resolved from: ${tracker.statusPayload.status_resolved_from}`;
        meta.append(line);
      }
      if (tracker?.statusKind === TRANSACTION_TIMEOUT_STATUS) {
        const line = document.createElement("div");
        line.className = "record-line";
        line.textContent = "Tracking timed out before a terminal transaction status was returned.";
        meta.append(line);
      }
      if (tracker?.lastError) {
        const line = document.createElement("div");
        line.className = "record-line";
        line.textContent = `Poll Error: ${truncateText(tracker.lastError)}`;
        meta.append(line);
      }
      card.append(meta);
      if (record.awaitingHash && !dispatching) {
        const dismiss = document.createElement("button");
        dismiss.type = "button";
        dismiss.className = "action-button small";
        dismiss.textContent = "Dismiss after checking history";
        dismiss.addEventListener("click", () => {
          removeUnconfirmedCall(record);
          if (!state.activeRequest) setBanner(requestStatus, "Warning dismissed. No transaction was cancelled.", "muted");
        });
        card.append(dismiss);
      }
      if (!paused && (tracker?.timedOut || tracker?.lastError)) {
        const check = document.createElement("button");
        check.type = "button";
        check.className = "action-button small";
        check.textContent = "Check status";
        check.addEventListener("click", () => enqueueTransactionTracking(record));
        card.append(check);
      }
      transactionHistoryList.append(card);
    }
  }

  remoteTransactionHistoryPreview.textContent = prettyJson(state.remoteTransactionHistory || {});
}

async function refreshRemoteTransactionHistory({ silent = false } = {}) {
  const environment = requestEnvironmentName();
  const identity = synchronizeReadIdentity();
  if (!environment) {
    renderTransactionTracker();
    return;
  }
  if (!silent) {
    setBanner(transactionSummary, "Refreshing remote transaction history...", "muted");
  }
  const query = new URLSearchParams({
    environment,
    limit: "10",
  });
  try {
    const { response, result } = await requestJson(`/api/transactions/history?${query.toString()}`);
    if (!isExplicitRemoteHistoryUnavailable(response, result)) {
      requireCompleteProxyRead(response, result, "Remote transaction history");
    }
    if (!isCurrentReadIdentity(identity)) {
      return;
    }
    state.remoteTransactionHistory = result;
    renderTransactionTracker();
  } catch (error) {
    renderTransactionTracker();
    if (!silent) {
      setBanner(transactionSummary, `Remote history refresh failed; retaining the last complete result: ${error.message || error}`, "warning");
    }
  }
}

function newCallAttempt(identity, contractKey, preview) {
  // Save only the call identity before dispatch. A reload can interrupt receipt delivery.
  return {
    id: `${Date.now()}-${Math.random().toString(16).slice(2, 8)}`,
    createdAtMs: Date.now(),
    actionType: "contract_call",
    environment: preview.environment,
    scopeKey: identity,
    contractKey,
    contractAddress: preview.contract_address,
    entrypoint: preview.entrypoint,
    requestPath: "/api/call",
    bridgeRelated: contractKey === BRIDGE_CONTRACT_KEY,
    awaitingHash: true,
  };
}

function removeUnconfirmedCall(record) {
  if (!record.awaitingHash) return;
  state.local.recentRequests = state.local.recentRequests.filter((entry) => entry !== record);
  persistLocalState();
  renderTransactionTracker();
}

function recordRequestFromResult(record, requestPayload, hash, submitted) {
  record.awaitingHash = false;
  record.txHashHex = hash;
  record.submitted = submitted;
  record.requestMetadata = buildRequestMetadataSnapshot(requestPayload);
  enqueueTransactionTracking(record);
  if (record.bridgeRelated && record.submitted) {
    applyBridgeBookmarksSnapshot(record.environment, record.requestMetadata?.bridgeIds);
  }
}

function pendingCallWarning(identity, preview) {
  const pending = state.local.recentRequests.find((record) => {
    const tracker = state.local.transactionStatuses[record.txHashHex];
    return record.scopeKey === identity && record.contractAddress === preview.contract_address
      && record.entrypoint === preview.entrypoint
      && (record.awaitingHash || (tracker && (!tracker.terminal || tracker.timedOut)));
  });
  if (pending?.awaitingHash) {
    return `An earlier ${preview.entrypoint} call has no verified hash. Check transaction history before sending again.`;
  }
  return pending
    ? `Earlier ${preview.entrypoint} transaction ${pending.txHashHex} is still unconfirmed. Check Transaction Tracker before repeating this action.`
    : "";
}

async function runRequest() {
  if (state.activeRequest) return;
  const identity = currentReadIdentity();
  const catalogRequest = state.catalogRequest;
  const contractKey = state.currentContract?.contract_key;
  const request = {};
  state.activeRequest = request;
  state.requestHash = null;
  runRequestButton.disabled = true;
  try {
    const preview = currentRequestPreview();
    requestPreview.textContent = prettyJson(preview);
    const mode = modeDisplay.value || "view";
    if (mode === "call") {
      const blocker = signedCallBlocker();
      if (blocker) throw new Error(blocker);
      const confirmed = await confirmSignedMutation({
        environment: preview.environment,
        authority: preview.authority || currentAuthority(),
        contract: contractKey || "Selected contract",
        contractAddress: preview.contract_address,
        action: "Run Call",
        entrypoint: preview.entrypoint,
        gasLimit: preview.gas_limit === "auto" ? "Automatic (up to 50,000,000)" : preview.gas_limit,
        requestPath: "/api/call",
        payload: preview.payload,
        warningText: [
          pendingCallWarning(identity, preview),
          collectGenericPayloadWarnings(preview.payload),
        ].filter(Boolean).join(" "),
      });
      if (!confirmed) {
        setBanner(requestStatus, "Cancelled before submission. No signed call was sent.", "muted");
        responsePreview.textContent = prettyJson({});
        return;
      }
      if (state.activeRequest !== request || !isCurrentReadIdentity(identity)
          || catalogRequest !== state.catalogRequest || signedCallBlocker()
          || JSON.stringify(currentRequestPreview()) !== JSON.stringify(preview)) {
        setBanner(requestStatus, "The request changed. Review it again before submitting.", "warning");
        return;
      }
      request.record = newCallAttempt(identity, contractKey, preview);
      recordRecentRequest(request.record);
    }
    setBanner(requestStatus, `Submitting ${mode} request...`, "muted");

    const { response, result } = await requestJson(mode === "call" ? "/api/call" : "/api/view", {
      method: "POST",
      headers: {
        "Content-Type": "application/json",
      },
      body: JSON.stringify(preview),
    });
    if (state.activeRequest !== request) return;
    const visible = isCurrentReadIdentity(identity);
    if (visible) responsePreview.textContent = prettyJson(result);
    if (mode === "call") {
      if (result?.ok === false && !result.submitted && !("attempted_tx_hash" in result) && !("tx_hash_hex" in result)
          && ([400, 403].includes(response.status) || ["call-simulate", "call-prepare"].includes(result.mode)
            || ["contract_call_simulation_failed", "contract_call_detached_signing_failed"].includes(result.error_code))) {
        removeUnconfirmedCall(request.record);
        if (visible) setBanner(requestStatus, "Call stopped before submission. Check the response for details.", "error");
        return;
      }
      const submitted = isCompleteProxyRead(response, result) && !result.incomplete && result.submitted === true;
      // The failed response can contain an untrusted upstream hash. Only
      // attempted_tx_hash is derived from the locally verified signed intent.
      const hash = submitted ? result.tx_hash_hex : result?.attempted_tx_hash;
      if (typeof hash !== "string" || !TRANSACTION_HASH.test(hash)) {
        if (visible) setBanner(requestStatus, "Submission unconfirmed. Check transaction history before sending again.", "warning");
        return;
      }
      if (visible) state.requestHash = hash;
      recordRequestFromResult(request.record, preview, hash, submitted);
    } else if (visible && isCompleteProxyRead(response, result)) {
      setBanner(requestStatus, `Request succeeded with upstream status ${result.upstream_status}.`, "success");
    } else if (visible) {
      setBanner(requestStatus, `Request failed with upstream status ${result?.upstream_status || response.status}.`, "error");
    }
  } catch (error) {
    if (state.activeRequest !== request || !isCurrentReadIdentity(identity)) return;
    responsePreview.textContent = prettyJson({
      ok: false,
      error: String(error),
    });
    if (request.record) {
      setBanner(requestStatus, "Submission unconfirmed. Check transaction history before sending again.", "warning");
    } else {
      setBanner(requestStatus, `Request failed: ${error}`, "error");
    }
  } finally {
    if (state.activeRequest === request) {
      state.activeRequest = null;
      if (request.record?.awaitingHash) renderTransactionTracker();
      renderEntrypointMeta();
    }
  }
}

async function copyText(value) {
  await navigator.clipboard.writeText(value);
}

async function refreshBridgeSnapshot({ silent = false } = {}) {
  const environment = state.currentEnvironment;
  const bridgeContract = bridgeContractForEnvironment(environment);
  if (!environment || !bridgeContract) {
    setBanner(bridgeSummary, "No bridge contract is available for the selected environment.", "error");
    return;
  }

  const authority = currentAuthority();
  if (!authority) {
    setBanner(bridgeSummary, "Set an authority before requesting a bridge snapshot.", "error");
    return;
  }
  const identity = synchronizeReadIdentity();

  const requestBody = {
    environment: environment.name,
    authority,
    gas_limit: Number(gasLimitInput.value || DEFAULT_GAS_LIMIT),
    asset_key: bridgeAssetKeyInput.value.trim() || undefined,
    route: bridgeRouteInput.value.trim() || undefined,
    transfer: bridgeTransferInput.value.trim() || undefined,
    message_id: bridgeMessageIdInput.value.trim() || undefined,
  };

  if (!state.bridgeSnapshot) {
    bridgeSnapshotPreview.textContent = prettyJson(requestBody);
  }
  if (!silent) {
    setBanner(bridgeSummary, "Refreshing bridge snapshot...", "muted");
  }
  try {
    const { response, result } = await requestJson("/api/bridge/inspect", {
      method: "POST",
      headers: {
        "Content-Type": "application/json",
      },
      body: JSON.stringify(requestBody),
    });
    requireCompleteProxyRead(response, result, "Bridge snapshot");
    if (!isCurrentReadIdentity(identity)) return;
    if (requestBody.route && !deriveRouteRemoteDomain(result, requestBody.route)) {
      throw new Error("Expected a registered mirror_route result for the requested bridge and route.");
    }
    state.bridgeSnapshot = result;
    bridgeSnapshotPreview.textContent = prettyJson(result);
    renderBridgeActionSummary();

    bookmarkCurrentBridgeValues();
    setBanner(
      bridgeSummary,
      `Bridge snapshot loaded from ${result.views.length} view call(s) for ${result.contract.contract_address}.`,
      "success"
    );
  } catch (error) {
    bridgeSnapshotPreview.textContent = prettyJson(state.bridgeSnapshot || {});
    setBanner(bridgeSummary, `Bridge snapshot failed; retaining the last complete result: ${error.message || error}`, "warning");
  }
}

function renderCounterpartyInsights() {
  sccpCounterpartyList.innerHTML = "";
  const counterparties = counterpartyCapabilities();

  if (!counterparties.length) {
    const card = document.createElement("div");
    card.className = "insight-card";
    card.textContent = "No live SCCP capability data is loaded for the selected environment.";
    sccpCounterpartyList.append(card);
    return;
  }

  for (const counterparty of counterparties) {
    const card = document.createElement("div");
    card.className = "insight-card";
    const heading = document.createElement("h4");
    heading.textContent = `${counterparty.chain} · domain ${counterparty.domain}`;
    card.append(heading);

    const lines = [
      `Codec: ${counterparty.counterparty_account_codec_key}`,
      `Route revisions: ${counterparty.routes.length}`,
      `Active revisions: ${counterparty.routes.filter((route) => route.activation?.activation === "bidirectional").length}`,
    ].filter(Boolean);
    for (const lineText of lines) {
      const line = document.createElement("p");
      line.textContent = lineText;
      card.append(line);
    }
    sccpCounterpartyList.append(card);
  }
}

function renderSccpDiscovery() {
  sccpCapabilitiesPreview.textContent = prettyJson(state.sccpCapabilities || {});
  sccpRegistryPreview.textContent = prettyJson(state.sccpRegistry || {});
  renderCounterpartyInsights();
  renderLanes(validateBridgeAction().counterparty);

  const capabilitiesOk = Boolean(state.sccpCapabilities?.ok);
  const registryOk = Boolean(state.sccpRegistry?.ok);
  if (capabilitiesOk && registryOk) {
    const routes = counterpartyCapabilities();
    const revisions = routes.reduce((count, entry) => count + entry.routes.length, 0);
    setBanner(
      proofStatusSummary,
      `Loaded SCCP V1 discovery for ${requestEnvironmentName()}: ${routes.length} governed routes, ${revisions} retained route revisions.`,
      "success"
    );
  } else if (state.currentEnvironment) {
    setBanner(
      proofStatusSummary,
      `SCCP discovery is incomplete for ${requestEnvironmentName()}. Capabilities status: ${state.sccpCapabilities?.upstream_status || "-"} | registry status: ${state.sccpRegistry?.upstream_status || "-"}`,
      "warning"
    );
  } else {
    setBanner(proofStatusSummary, "Select an environment to inspect SCCP discovery.", "muted");
  }
}

async function refreshSccpDiscovery({ silent = false } = {}) {
  const environment = requestEnvironmentName();
  const identity = synchronizeReadIdentity();
  if (!environment) {
    renderSccpDiscovery();
    return;
  }
  if (!silent) {
    setBanner(proofStatusSummary, "Refreshing SCCP discovery...", "muted");
  }
  const query = new URLSearchParams({ environment });
  try {
    const [capabilitiesResponse, registryResponse] = await Promise.all([
      requestJson(`/api/sccp/capabilities?${query.toString()}`),
      requestJson(`/api/sccp/registry?${query.toString()}`),
    ]);
    requireCompleteProxyRead(capabilitiesResponse.response, capabilitiesResponse.result, "SCCP capabilities");
    requireCompleteProxyRead(registryResponse.response, registryResponse.result, "SCCP registry");
    if (!isCurrentReadIdentity(identity)) return;
    const capabilities = capabilitiesResponse.result.response_json;
    const registry = registryResponse.result.response_json;
    if (!Number.isSafeInteger(capabilities?.committed_height) || capabilities.committed_height < 1
        || !Array.isArray(capabilities.light_client_profiles)) {
      throw new Error("Unexpected native SCCP capabilities");
    }
    if (!Array.isArray(registry) || !registry.every((route) =>
      typeof route?.route_id === "string" && route.route_id === sccpNetworks.get(route.network?.network)?.routeId
      && route.revisions && typeof route.revisions === "object" && !Array.isArray(route.revisions)
      && Object.values(route.revisions).every((revision) => typeof revision?.activation?.activation === "string")
    )) {
      throw new Error("Unexpected native SCCP registry");
    }
    state.sccpCapabilities = capabilitiesResponse.result;
    state.sccpRegistry = registryResponse.result;
    renderSccpDiscovery();
    renderBridgeWorkspace();
  } catch (error) {
    renderSccpDiscovery();
    if (!silent) {
      setBanner(proofStatusSummary, `SCCP discovery refresh failed; retaining the last complete result: ${error.message || error}`, "warning");
    }
  }
}

function normalizeProofLookupMessageId() {
  const explicit = proofLookupMessageIdInput.value.trim();
  const bridgeValue = bridgeMessageIdInput.value.trim();
  const normalized = normalizeHexIdentifier(explicit || bridgeValue);
  return /^[0-9a-f]{64}$/.test(normalized) && !/^0{64}$/.test(normalized) ? normalized : "";
}

function outboundProofPending(status) {
  const outbound = status?.detail?.state;
  return status?.direction === "outbound" && outbound?.state === "recorded" && outbound.detail?.provable === false;
}

function renderProofLookupResults() {
  const messageId = normalizeProofLookupMessageId();
  const visible = messageId && state.proofLookup.messageId === messageId;
  sccpBundlePreview.textContent = prettyJson((visible && state.proofLookup.bundle) || {});
  sccpMessageStatusPreview.textContent = prettyJson((visible && state.proofLookup.messageStatus) || {});

  if (visible && !state.proofLookup.bundle && outboundProofPending(state.proofLookup.messageStatus?.response_json)) {
    setBanner(proofLookupSummary, `Outbound message ${messageId} is recorded. Its proof is pending.`, "warning");
  } else if (visible && (state.proofLookup.bundle || state.proofLookup.messageStatus)) {
    setBanner(
      proofLookupSummary,
      `Loaded SCCP lookup for ${messageId}.`,
      "success"
    );
  } else {
    setBanner(proofLookupSummary, "Enter a 64-character lowercase nonzero message id to load the canonical bundle and message status.", "muted");
  }
}

async function lookupSccpResource(kind) {
  const environment = requestEnvironmentName();
  const messageId = normalizeProofLookupMessageId();
  if (!environment) {
    setBanner(proofLookupSummary, "Select an environment before looking up SCCP proof surfaces.", "error");
    return;
  }
  if (!messageId) {
    setBanner(proofLookupSummary, "Message Id is required for proof lookup.", "error");
    return;
  }

  const pathMap = {
    bundle: `/api/sccp/messages/${messageId}/proof`,
    messageStatus: `/api/sccp/messages/${messageId}`,
  };
  const query = new URLSearchParams({ environment });
  const identity = synchronizeReadIdentity();
  setBanner(proofLookupSummary, `Loading ${kind}...`, "muted");
  const { response, result } = await requestJson(`${pathMap[kind]}?${query.toString()}`);
  requireCompleteProxyRead(response, result, `SCCP ${kind}`);
  if (!isCurrentReadIdentity(identity) || normalizeProofLookupMessageId() !== messageId) return;
  if (state.proofLookup.messageId !== messageId) {
    state.proofLookup = { messageId, bundle: null, messageStatus: null };
  }
  state.proofLookup[kind] = result;
  upsertBookmark("messageIds", messageId);
  rememberProofLookup(messageId, [kind]);
  renderBridgeBookmarks();
  renderProofLookupResults();
}

async function lookupAllSccpResources() {
  const environment = requestEnvironmentName();
  const messageId = normalizeProofLookupMessageId();
  if (!environment || !messageId) {
    setBanner(proofLookupSummary, "Select an environment and message id before running a full proof lookup.", "error");
    return;
  }
  setBanner(proofLookupSummary, "Loading native proof and message status...", "muted");
  const identity = synchronizeReadIdentity();
  const query = new URLSearchParams({ environment });
  const path = `/api/sccp/messages/${messageId}`;
  const messageStatus = await requestJson(`${path}?${query}`);
  requireCompleteProxyRead(messageStatus.response, messageStatus.result, "SCCP message status");
  if (!isCurrentReadIdentity(identity) || normalizeProofLookupMessageId() !== messageId) return;
  state.proofLookup = { messageId, messageStatus: messageStatus.result, bundle: null };
  renderProofLookupResults();
  const kinds = ["messageStatus"];
  const status = messageStatus.result.response_json;
  if (status.direction === "outbound" && !outboundProofPending(status)) {
    const bundle = await requestJson(`${path}/proof?${query}`);
    requireCompleteProxyRead(bundle.response, bundle.result, "SCCP outbound proof");
    if (!isCurrentReadIdentity(identity) || normalizeProofLookupMessageId() !== messageId) return;
    state.proofLookup.bundle = bundle.result;
    kinds.push("bundle");
  }
  upsertBookmark("messageIds", messageId);
  rememberProofLookup(messageId, kinds);
  renderBridgeBookmarks();
  renderProofLookupResults();
}

async function fetchCatalog() {
  const token = ++state.catalogRequest;
  state.catalogReady = false;
  Object.keys(state.local.transactionStatuses).forEach(stopTransactionPolling);
  renderTransactionTracker();
  renderEntrypointMeta();
  setBanner(requestStatus, "Loading deployment catalog...", "muted");
  const read = await requestJson("/api/catalog").catch((error) => {
    if (token === state.catalogRequest) throw error;
  });
  if (token !== state.catalogRequest) return;
  const { response, result } = read;
  if (!response.ok || !Array.isArray(result?.environments) || result.ok === false || result.incomplete) {
    throw new Error("Deployment catalog is unavailable or incomplete.");
  }
  state.catalog = result;
  state.environments = result.environments;
  renderEnvironmentOptions();
  renderSelectionState();
  state.catalogReady = true;
  renderTransactionTracker();
  resumeTrackedTransactions();
  renderEntrypointMeta();
  requestPreview.textContent = prettyJson({});
  responsePreview.textContent = prettyJson({});
  bridgeSnapshotPreview.textContent = prettyJson(state.bridgeSnapshot || {});
  renderProofLookupResults();
  await Promise.all([
    refreshRemoteTransactionHistory({ silent: true }),
    refreshSccpDiscovery({ silent: true }),
  ]);
  if (token !== state.catalogRequest) return;
  const repoLabel = result.repo_name || result.repo_root || "repository";
  setBanner(
    requestStatus,
    `Loaded ${state.environments.length} environment(s) from ${repoLabel}.`,
    "success"
  );
}

function clearLocalHistory() {
  state.requestHash = null;
  state.activeRequest = null;
  renderEntrypointMeta();
  Object.keys(state.local.transactionStatuses).forEach((txHashHex) => {
    stopTransactionPolling(txHashHex);
  });
  state.local.recentRequests = [];
  state.local.transactionStatuses = {};
  persistLocalState();
  renderTransactionTracker();
}

function clearBridgeBookmarks() {
  const environment = requestEnvironmentName();
  for (const key of Object.keys(state.local.bridgeBookmarks)) {
    state.local.bridgeBookmarks[key] = (state.local.bridgeBookmarks[key] || []).filter((entry) => entry.environment !== environment);
  }
  persistLocalState();
  renderBridgeBookmarks();
}

function clearOperatorState() {
  clearLocalHistory();
  clearInvocationDraft();
  renderEntrypointMeta();
  renderBridgeWorkspace();
  state.local.bridgeBookmarks = defaultBridgeBookmarks();
  state.local.proofLookups = [];
  state.proofLookup = {
    messageId: "",
    bundle: null,
    artifact: null,
    job: null,
  };
  persistLocalState();
  renderTransactionTracker();
  renderBridgeBookmarks();
  renderProofLookupHistory();
  renderProofLookupResults();
  setBanner(requestStatus, "Cleared browser-local operator state.", "success");
}

function applyBookmarkValue(inputElement, value) {
  if (!value) {
    return;
  }
  inputElement.value = value;
  renderBridgeWorkspace();
}

function resumeTrackedTransactions() {
  for (const [txHashHex, tracker] of Object.entries(state.local.transactionStatuses)) {
    if (!tracker.terminal) {
      pollTransactionStatus(txHashHex).catch((error) => {
        console.error("transaction poll failed", error);
      });
    }
  }
}

environmentSelect.addEventListener("change", async () => {
  authorityInput.value = "";
  renderSelectionState();
  renderProofLookupResults();
  await Promise.all([
    refreshRemoteTransactionHistory({ silent: true }),
    refreshSccpDiscovery({ silent: true }),
  ]);
});

contractFilter.addEventListener("input", () => {
  state.currentContract = null;
  state.currentEntrypoint = null;
  renderSelectionState();
});

contractSelect.addEventListener("change", () => {
  state.currentContract = selectedContract();
  renderContractMeta();
  renderEntrypoints();
  state.currentEntrypoint = selectedEntrypoint();
  renderEntrypointMeta();
});

entrypointSelect.addEventListener("change", () => {
  state.currentEntrypoint = selectedEntrypoint();
  renderEntrypointMeta();
});

authorityInput.addEventListener("input", () => {
  synchronizeReadIdentity();
  renderEntrypointMeta();
  bridgeSnapshotPreview.textContent = prettyJson(state.bridgeSnapshot || {});
  renderSccpDiscovery();
  renderProofLookupResults();
  renderTransactionTracker();
  queueBridgeAssetDefinitionResolution();
  renderBridgeWorkspace();
});

gasLimitInput.addEventListener("input", renderEntrypointMeta);

bridgeActionSelect.addEventListener("change", renderBridgeWorkspace);

bridgeAssetDefinitionInput.addEventListener("input", queueBridgeAssetDefinitionResolution);

[
  bridgeAssetKeyInput,
  bridgeRouteInput,
  bridgeTransferInput,
  bridgeMessageIdInput,
  bridgeVaultAccountInput,
  bridgeRecipientInput,
  bridgeHomeDomainInput,
  bridgeRemoteDomainInput,
  bridgeDecimalsInput,
  bridgeAmountInput,
].forEach((element) => {
  element.addEventListener("input", () => {
    renderBridgeWorkspace();
  });
});

proofLookupMessageIdInput.addEventListener("input", () => {
  const normalized = normalizeHexIdentifier(proofLookupMessageIdInput.value);
  if (normalized) {
    proofLookupMessageIdInput.value = normalized;
  }
  renderProofLookupResults();
});

refreshCatalogButton.addEventListener("click", () => {
  fetchCatalog().catch((error) => {
    setBanner(requestStatus, `Failed to refresh catalog: ${error}`, "error");
  });
});

refreshTransactionHistoryButton.addEventListener("click", () => {
  refreshRemoteTransactionHistory().catch((error) => {
    setBanner(transactionSummary, `Failed to refresh remote transaction history: ${error}`, "error");
  });
});

clearLocalHistoryButton.addEventListener("click", clearLocalHistory);
clearOperatorStateButton.addEventListener("click", clearOperatorState);
bookmarkCurrentBridgeButton.addEventListener("click", bookmarkCurrentBridgeValues);
clearBridgeBookmarksButton.addEventListener("click", clearBridgeBookmarks);

bookmarkAssetKeySelect.addEventListener("change", () => applyBookmarkValue(bridgeAssetKeyInput, bookmarkAssetKeySelect.value));
bookmarkRouteSelect.addEventListener("change", () => applyBookmarkValue(bridgeRouteInput, bookmarkRouteSelect.value));
bookmarkTransferSelect.addEventListener("change", () => applyBookmarkValue(bridgeTransferInput, bookmarkTransferSelect.value));
bookmarkMessageIdSelect.addEventListener("change", () => {
  applyBookmarkValue(bridgeMessageIdInput, bookmarkMessageIdSelect.value);
  proofLookupMessageIdInput.value = bookmarkMessageIdSelect.value;
});
recentProofLookupSelect.addEventListener("change", () => {
  proofLookupMessageIdInput.value = recentProofLookupSelect.value;
});

templatePayloadButton.addEventListener("click", fillPayloadTemplate);
clearPayloadButton.addEventListener("click", () => {
  payloadInput.value = "";
});
runRequestButton.addEventListener("click", runRequest);
copyRequestButton.addEventListener("click", () => copyText(requestPreview.textContent));
copyResponseButton.addEventListener("click", () => copyText(responsePreview.textContent));

selectBridgeContractButton.addEventListener("click", () => {
  selectContractByKey(BRIDGE_CONTRACT_KEY);
  showInvocation();
});
refreshBridgeSnapshotButton.addEventListener("click", () => {
  refreshBridgeSnapshot().catch((error) => {
    setBanner(bridgeSummary, `Bridge snapshot failed: ${error}`, "error");
  });
});
copyBridgeSnapshotButton.addEventListener("click", () => copyText(bridgeSnapshotPreview.textContent));
buildBridgeRequestButton.addEventListener("click", buildBridgeRequestFromForm);
bridgeTemplateButtons.forEach((button) => {
  button.addEventListener("click", () => {
    applyBridgeTemplate(button.dataset.bridgeTemplate);
  });
});

refreshSccpDiscoveryButton.addEventListener("click", () => {
  refreshSccpDiscovery().catch((error) => {
    setBanner(proofStatusSummary, `Failed to refresh SCCP discovery: ${error}`, "error");
  });
});
lookupSccpAllButton.addEventListener("click", () => {
  lookupAllSccpResources().catch((error) => {
    setBanner(proofLookupSummary, `Proof lookup failed: ${error}`, "error");
  });
});
lookupSccpBundleButton.addEventListener("click", () => {
  lookupSccpResource("bundle").catch((error) => {
    setBanner(proofLookupSummary, `Bundle lookup failed: ${error}`, "error");
  });
});
lookupSccpMessageStatusButton.addEventListener("click", () => {
  lookupSccpResource("messageStatus").catch((error) => {
    setBanner(proofLookupSummary, `Message status lookup failed: ${error}`, "error");
  });
});

renderBridgeWorkspace();
renderSccpDiscovery();
renderProofLookupResults();
renderTransactionTracker();

fetchCatalog().catch((error) => {
  setBanner(requestStatus, `Failed to load catalog: ${error}`, "error");
  responsePreview.textContent = prettyJson({
    ok: false,
    error: String(error),
  });
});
