"""Compare console and trader storage histories with the Lean projections."""
import json
from pathlib import Path
import re
import subprocess
import unittest

from lean_test_support import build_lean_modules


ROOT = Path(__file__).resolve().parents[1]
TAB = "soraswap.trader.pendingTrades.v1"

ALICE = ["dev", "chain-a", "https://one.invalid", "alice"]
BOB = [*ALICE[:3], "bob"]
CHAIN = ["dev", "chain-b", *ALICE[2:]]
TORII = [*ALICE[:2], "https://two.invalid", "alice"]
ENV = ["other", *ALICE[1:]]
BLANK = [*ALICE[:3], ""]
EARLY = {"label": "Swap", "startedAtMs": 100, "note": "local note", "request": {"detail": "private"}}
LATER = {"label": "Swap", "startedAtMs": 200, "hash": "ab" * 32, "error": "local diagnostic"}
DONE = {**LATER, "outcome": {"kind": "Applied"}}
ACTIONS = [
    ("select", ALICE), ("save", [EARLY, EARLY]),
    ("select", BOB), ("save", [LATER]),
    ("select", CHAIN), ("save", [EARLY]),
    ("select", TORII), ("save", [LATER]),
    ("select", ENV), ("save", [EARLY]),
    ("select", ALICE), ("save", [DONE, LATER]), ("save", [DONE]),
    ("select", BOB), ("clear", BLANK), ("select", ALICE),
    ("save", [LATER]), ("clear", BLANK), ("clear", BLANK),
    ("select", BOB), ("save", [EARLY]), ("save", [DONE]),
]


def trader_history(actions=ACTIONS, *, raw=False):
    js = (ROOT / "ui/trader/app.js").read_text()
    declarations = [re.search(r"const STORAGE_KEYS = \{[^}]+\};", js).group()]
    for name in ("PENDING_TRADES_KEY", "TRANSACTION_HASH"):
        declarations.append(re.search(rf"const {name} = [^;]+;", js).group())
    for name in ("currentAuthority", "tradeScope", "persistPendingTrades", "loadPendingTrades",
                 "clearStorage", "clearTraderState", "applyEnvironment"):
        start = js.index(f"function {name}(")
        declarations.append(js[start:js.index("\n}", start) + 2])
    scenario = """
const actions = JSON.parse(require("fs").readFileSync(0, "utf8"));
const tab = new Map();
const writes = [];
const sessionStorage = {
  getItem: key => tab.get(key),
  setItem(key, text) { writes.push([key, text]); tab.set(key, text); },
  removeItem(key) { writes.push([key, null]); tab.delete(key); }
};
function noop() {}
const localStorage = {removeItem: noop}, statusBanner = {}, environmentSelect = {}, authorityInput = {};
const resolveRouterContract = noop, synchronizeWorkspaceIdentity = noop, renderDeploymentSummary = noop,
      syncTradeControls = noop, stopLiveInfrastructure = noop, cancelTradeStatusChecks = noop,
      renderWorkspace = noop, ensureLiveFollow = noop, setBanner = noop;
const state = {local: {authorityByEnvironment: {}}, tradeSessions: new Map()};
const ACTION_RAILS = {swaps: {actions: [{label: "Swap"}]}};
const observations = [];
for (const [op, data] of actions) {
  if (op === "select") {
    const [name, chain, torii_url, authority] = data;
    state.currentEnvironment = {name, chain_fingerprint: {chain}, torii_url};
    state.environments = [state.currentEnvironment];
    authorityInput.value = " " + authority + " ";
  } else if (op === "save") {
    const scope = tradeScope();
    state.tradeSessions.set(scope, {scope, receipts: data});
    persistPendingTrades();
  } else {
    clearTraderState();
  }
  // Decode into a fresh session map without changing the ongoing history.
  const previous = state.tradeSessions;
  state.tradeSessions = new Map();
  loadPendingTrades();
  const scope = tradeScope();
  const selected = (state.tradeSessions.get(scope)?.receipts || []).map(
    ({hash, label, startedAtMs}) => ({scope, receipt: hash ? {hash, label} : {label, startedAtMs}}));
  observations.push([scope, Object.fromEntries(tab), selected, writes.splice(0)]);
  state.tradeSessions = previous;
}
process.stdout.write(JSON.stringify(observations));
"""
    result = subprocess.run(["node", "-e", "\n".join(declarations) + scenario],
                            input=json.dumps(actions), check=True, text=True, capture_output=True)
    observations = json.loads(result.stdout)
    if raw:
        return observations
    return [[scope, {k: json.loads(v) for k, v in tab.items()}, selected]
            for scope, tab, selected, _ in observations]


def lean_action(op, data):
    if op != "save":
        return f".{op} ⟨" + ", ".join(map(json.dumps, data)) + "⟩"
    terms = []
    for receipt in data:
        fields = [json.dumps(str(receipt.get(k, ""))) for k in ("label", "hash", "startedAtMs")]
        flags = [json.dumps(bool(receipt.get(k))) for k in ("hash", "outcome")]
        terms.append("receipt " + " ".join(fields + flags))
    return ".save [" + ", ".join(terms) + "]"


def lean_rows(entries):
    rows = []
    for entry in entries:
        scope = json.loads(entry["scope"])
        fields = [f"({json.dumps(k)}, {json.dumps(str(v))})" for k, v in entry["receipt"].items()]
        rows.append(f"({json.dumps(scope)}, [{', '.join(fields)}])")
    return "[" + ", ".join(rows) + "]"


PREAMBLE = """
import SoraSwap.StorageHistory
open SoraSwap SoraSwap.StorageHistory
namespace StorageFixture

def receipt (label hash started : String) (hasHash resolved : Bool) : Privacy.Receipt :=
  ⟨fun _ => "ignored", fun field => match field with
    | "label" => label
    | "hash" => hash
    | "startedAtMs" => started
    | _ => "hidden", hasHash, resolved⟩

def empty : Browser := ⟨⟨"", "", "", ""⟩, [], fun _ => none⟩
def tab : Persistence.Slot := .tab Privacy.Source.sessionKey
"""


class StorageHistory(unittest.TestCase):
    def check_lean(self, program):
        build_lean_modules("SoraSwap.StorageHistory")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PREAMBLE + program + "\nend StorageFixture",
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_console_and_trader_partial_clears(self):
        def declarations(ui, helpers, constants):
            text = (ROOT / "ui" / ui / "app.js").read_text()
            parts = [re.search(rf"const {name} = [^;]+;", text).group() for name in constants]
            for name in helpers.split():
                start = text.index(f"function {name}(")
                parts.append(text[start:text.index("\n}", start) + 2])
            return "\n".join(parts)

        console = declarations("contract_console", """
            saveStorage persistLocalState defaultBridgeBookmarks isSensitiveJsonKey truncateText
            summarizeJsonValue buildRequestMetadataSnapshot addUniqueValue extractBridgeBookmarkSnapshot
            clearLocalHistory clearOperatorState
        """, ["STORAGE_KEYS", "SENSITIVE_JSON_KEYS"])
        trader = declarations("trader", "tradeScope persistPendingTrades clearStorage clearTraderState",
                              ["STORAGE_KEYS", "PENDING_TRADES_KEY"])
        script = """
function run(changed, failures, route) {
  const log = [], storage = {};
  function store(kind) {
    function write(key, value) {
      const slot = kind + key, ok = !failures.includes(log.length);
      if (ok && value === null) delete storage[slot];
      if (ok && value !== null) storage[slot] = value;
      log.push([slot, value, ok, {...storage}]);
      if (!ok) throw new Error("simulated unavailable storage");
    }
    return {setItem: write, removeItem: key => write(key, null)};
  }
  const localStorage = store("local/"), sessionStorage = store("tab/"), window = {localStorage};
  function noop() {}
  const setBanner = noop;
  function saveConsole() {
""" + console + """
    const requestStatus = {}, renderEntrypointMeta = noop, renderTransactionTracker = noop,
          renderBridgeWorkspace = noop, clearInvocationDraft = noop, renderBridgeBookmarks = noop,
          renderProofLookupHistory = noop, renderProofLookupResults = noop;
    const args = changed
      ? {payload:{pass_phrase:["delta"],route},items:[{}],"api-Key":{}}
      : {"Private-Key":"alpha",payload:{route,Authorization:"beta"},items:[{Token:"gamma"}]};
    const state = {local:{recentRequests:[{requestMetadata:buildRequestMetadataSnapshot(args)},
      {awaitingHash:true}],transactionStatuses:{},bridgeBookmarks:{routes:["west"]},proofLookups:["id"]}};
    persistLocalState();
    return clearOperatorState;
  }
  function saveTrader() {
""" + trader + """
    const currentAuthority = () => "account", cancelTradeStatusChecks = noop, stopLiveInfrastructure = noop,
          applyEnvironment = noop, renderWorkspace = noop, syncTradeControls = noop,
          ensureLiveFollow = noop, statusBanner = {};
    const state = {local:{},currentEnvironment:{name:"local",chain_fingerprint:{chain:"chain"},
                   torii_url:"endpoint"}, tradeSessions:new Map()};
    const receipts = [{label:"swap",hash:"h",note:changed ? "second" : "first"}];
    if (changed) receipts.unshift({label:"done",outcome:"Applied"});
    state.tradeSessions.set(tradeScope(), {scope:tradeScope(), receipts});
    persistPendingTrades();
    return clearTraderState;
  }
  const clearConsole = saveConsole(), clearTrader = saveTrader();
  clearConsole();
  clearTrader();
  return log;
}
const trials = [run(false,[11,13],"west"),run(true,[11,13],"west"),run(false,[],"west"),run(true,[],"east")];
process.stdout.write(JSON.stringify(trials));
"""
        result = subprocess.run(["node", "-e", script], check=True, text=True, capture_output=True)
        first, edited, complete, public = json.loads(result.stdout)
        self.assertEqual(first, edited)
        self.assertNotEqual(complete[0][1], public[0][1])
        self.assertEqual(json.loads(first[0][1])[0]["requestMetadata"]["preview"],
                         {"payload": {"route": "west"}, "items": ["{...}"]})
        self.assertEqual(json.loads(first[-1][3]["tab/" + TAB])[0]["receipt"], {"hash": "h", "label": "swap"})
        self.assertEqual(json.loads(first[-1][3]["local/soraswap.contractConsole.bridgeBookmarks.v1"]),
                         {"routes": ["west"]})
        self.assertNotIn("tab/" + TAB, complete[-1][3])

        # Compare attempts, set/remove choices, outcomes and occupied slots after each step.
        build_lean_modules("SoraSwap.StorageFailureExamples")
        lean = """import SoraSwap.StorageFailureExamples
open SoraSwap StorageFailures StorageFailureExamples
def tag : Persistence.Slot → String
  | .tab name => "tab/" ++ name
  | .persistent name => "local/" ++ name
def brief (a : Attempt) : List String :=
  [tag a.operation.1,toString a.operation.2.isSome,toString a.accepted] ++
    ((Persistence.slots false ++ Persistence.slots true).filter fun k => (a.after k).isSome).map tag
#eval [(observed partialClear left).log.map brief,(observed allow left).log.map brief]
"""
        check = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                               cwd=ROOT / "formal", input=lean, capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        for actual, expected in zip((first, complete), json.loads(check.stdout), strict=True):
            self.assertEqual([[k, json.dumps(v is not None), json.dumps(ok), *sorted(store)]
                              for k, v, ok, store in actual], [[*row[:3], *sorted(row[3:])] for row in expected])

    def test_trader_writes_and_matching_reloads(self):
        observations = trader_history()
        self.assertEqual(len(observations), len(ACTIONS))
        self.assertEqual(len(observations[10][1][TAB]), 6)
        self.assertEqual(len(observations[10][2]), 2)
        self.assertEqual(observations[12][2], [])
        self.assertTrue(observations[12][1][TAB])
        self.assertEqual(observations[-1][1], {})
        terms = ",\n  ".join(lean_action(*action) for action in ACTIONS)
        program = f"def events : List Event := [\n  {terms}]\n"
        for i, (scope, tab, matching) in enumerate(observations, 1):
            self.assertIn(set(tab), [set(), {TAB}])
            rows = lean_rows(tab.get(TAB, []))
            stored = f"some (encode {rows})" if tab else "none"
            program += f"""
example (encode : Encode) :
    let b := run encode empty (events.take {i})
    b.selected.key = {json.dumps(json.loads(scope))} ∧
    pack b.sessions = {rows} ∧ b.store tab = {stored} ∧
    matching b.selected (pack b.sessions) = {lean_rows(matching)} := ⟨rfl, rfl, rfl, rfl⟩
"""
        self.check_lean(program)

    def test_independent_edits_and_intermediate_storage(self):
        paired = []
        for i, (op, data) in enumerate(ACTIONS):
            if op != "save":
                paired.append((op, data))
                continue
            rows = [{**r, "note": f"replacement {i}", "request": {"id": i},
                     **({"startedAtMs": i + 1000} if r.get("hash") else {})}
                    for r in data if not r.get("outcome")]
            paired.append((op, [{**DONE, "label": f"resolved {i}"}, *rows, DONE]))
        raw = trader_history(raw=True)
        self.assertEqual(raw, trader_history(paired, raw=True))
        self.assertEqual(raw[1][3], [[TAB, raw[1][1][TAB]]])
        self.assertEqual(raw[-1][3], [[TAB, None]])
        self.check_lean("""
def alice : Scope := ⟨"dev", "chain-a", "node", "alice"⟩
def bob : Scope := {alice with authority := "bob"}
def old := receipt "Swap" "h" "100" true false
def done := receipt "another" "irrelevant" "200" true true
def change (note time : String) :=
  Persistence.changeDetails (fun _ k => if k = "startedAtMs" then time else note) old
def early := receipt "Swap" "" "300" false false
def initial : Browser := {empty with selected := alice}
def xs : List Event := [.save [old, done], .save [old], .select bob, .save [early], .clear alice]
def ys : List Event := [.save [change "x" "101"], .save [done, change "y" "202", done],
  .select bob, .save [done, early], .clear alice]
theorem aligned : Aligned xs ys :=
  ⟨.save rfl, .save rfl, .select _, .save rfl, .clear _, trivial⟩
example (encode : Encode) : observations encode initial xs = observations encode initial ys :=
  (raw encode (s := initial) (t := initial) ⟨rfl,rfl,rfl⟩ aligned).1
example (encode : Encode) (i : Nat) :
    (run encode initial (xs.take i)).store = (run encode initial (ys.take i)).store :=
  (raw encode (s := initial) (t := initial) ⟨rfl,rfl,rfl⟩ aligned).2 i

-- A change to a selected field is observable even though the next clear erases it.
def emit (rows : List Row) :=
  if rows = [(alice.key, [("hash","h"), ("label","Swap")])] then "expected" else "different"
def saved (label : String) : List Event := [.save [receipt label "h" "100" true false], .clear alice]
example : (run emit initial (saved "Swap")).store tab = none ∧
    (run emit initial (saved "Changed")).store tab = none := ⟨rfl,rfl⟩
example : observations emit initial (saved "Swap") ≠ observations emit initial (saved "Changed") := by
  intro h
  have bad : some "expected" = some "different" :=
    congrArg (fun os => os.head?.bind (fun o => o.1.head?.bind Prod.snd)) h
  contradiction

-- The first reset pass still exposes previous lookups. The second overwrites them.
def lookupAt (i : Nat) :=
  (observations emit initial [.clearConsole (fun _ => "previous")]).head?.bind fun o =>
    o.2[i]?.bind fun store => store (.persistent "soraswap.contractConsole.proofLookups.v1")
example : lookupAt 0 = none ∧ lookupAt 4 = some "previous" ∧ lookupAt 8 = some "[]" :=
  ⟨rfl,rfl,rfl⟩
""")

    def test_cross_app_clears_and_hidden_details(self):
        self.check_lean("""
def alice : Scope := ⟨"dev", "chain-a", "node", "alice"⟩
def bob : Scope := {alice with authority := "bob"}
def persistent (k : String) := Persistence.Slot.persistent k
def prefs := persistent "soraswap.trader.authorityByEnvironment.v1"
def history := persistent "soraswap.contractConsole.recentRequests.v1"
def writesBoth : List Event := [.prefer ⟨1, by decide⟩ (fun _ => "accounts"), .console (fun _ => "console"),
  .select alice, .save [receipt "Swap" "hash" "123" true false]]

example (encode : Encode) :
    let b := run encode empty (writesBoth ++ [.clearConsole (fun _ => "prior")])
    b.store history = some "[]" ∧ b.store prefs = some "accounts" ∧
    b.store tab = (run encode empty writesBoth).store tab := ⟨rfl, rfl, rfl⟩
example (encode : Encode) :
    let b := run encode empty (writesBoth ++ [.clear bob])
    b.store history = some "console" ∧ b.store prefs = none ∧ b.store tab = none := ⟨rfl, rfl, rfl⟩
example (encode : Encode) (xs : List Event) (f : Edit) :
    (run encode empty (xs.map (editEvent f))).store = (run encode empty xs).store :=
  hidden encode f empty xs
example (encode : Encode) (a b : Browser) (xs : List Event) :
    (run encode a (.clear bob :: xs)).store tab = (run encode b (.clear bob :: xs)).store tab :=
  (trader_cleared encode a b bob xs).2.2 tab (.head _)

-- A two-value codec for the exact nonempty snapshots reached here.
def aliceRow : Row := (alice.key, [("hash", "hash"), ("label", "Swap")])
def bobRow : Row := (bob.key, [("label", "Swap"), ("startedAtMs", "456")])
def writeRows (rows : List Row) := if rows = [aliceRow] then "one" else "two"
def readRows (value : String) := if value = "one" then [aliceRow] else [aliceRow, bobRow]
def more : List Event := writesBoth ++ [.select bob, .save [receipt "Swap" "" "456" false false]]
def left : List Event := .clear alice :: writesBoth
def right : List Event := .clear alice :: more
theorem first : Roundtrip writeRows readRows (run writeRows empty left) := fun _ => rfl
theorem second : Roundtrip writeRows readRows (run writeRows empty right) := fun _ => rfl
theorem initial : Synced writeRows empty := rfl
example : (run writeRows empty left).store tab = some "one" ∧
    (run writeRows empty right).store tab = some "two" := ⟨rfl, rfl⟩
example : reminders readRows alice (run writeRows empty left) =
    reminders readRows alice (run writeRows empty right) :=
  separated alice initial initial left right first second rfl rfl
example : ∃ l rs u r, more = l ++ Event.save rs :: u ∧ l.foldl selection alice = alice ∧
    changes alice alice u = [] ∧ r ∈ rs ∧ r.resolved = false ∧
    Privacy.stored (bind alice r) = aliceRow := by
  have seen : aliceRow ∈ reminders readRows alice (run writeRows empty right) := .head _
  exact (after_clear empty alice alice more aliceRow second).mp seen
""")


if __name__ == "__main__":
    unittest.main()
