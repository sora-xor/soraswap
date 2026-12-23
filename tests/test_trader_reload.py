"""Compare the trader's cold starts and rejection paths with Lean. No browser or network."""
import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_storage_history import ALICE, BOB, TAB, lean_rows

ROOT = Path(__file__).resolve().parents[1]


def run_trader(scenario, data):
    source = (ROOT / "ui/trader/app.js").read_text()
    # Use the actual action catalog and hash grammar. Review callbacks are never called.
    declarations = [source[:source.index("\n};", source.index("const ACTION_RAILS = ")) + 3]]
    for name in ("launchpadAllocationTerms", "launchpadSaleTerms", "loadPendingTrades",
                 "persistPendingTrades", "clearTraderState", "clearStorage", "applyEnvironment"):
        prefix = "async " if name.startswith("launchpad") else ""
        start = source.index(f"{prefix}function {name}(")
        declarations.append(source[start:source.index("\n}", start) + 2])
    harness = """
const input = JSON.parse(require("fs").readFileSync(0, "utf8"));
let tab = input.rows.length ? JSON.stringify(input.rows) : null;
const state = {local: {authorityByEnvironment: {}}, environments: [], tradeSessions: new Map()};
const attempts = [];
let readable = true;
const sessionStorage = {
  getItem(key) {
    if (key !== input.key) throw new Error("unexpected key");
    if (!readable) throw new Error("synthetic read failure");
    return tab;
  },
  setItem(key, value) { attempts.push([key, true]); tab = value; },
  removeItem(key) {
    const success = attempts.length !== 1 || !input.fail;
    attempts.push([key, success]);
    if (!success) throw new Error("synthetic removal failure");
    tab = null;
  }
};
const localStorage = { removeItem(key) { attempts.push([key, true]); } };
const noop = () => {}, statusBanner = {}, environmentSelect = {}, authorityInput = {};
const resolveRouterContract = noop, synchronizeWorkspaceIdentity = noop, renderDeploymentSummary = noop,
      syncTradeControls = noop, stopLiveInfrastructure = noop, cancelTradeStatusChecks = noop,
      renderWorkspace = noop, ensureLiveFollow = noop, setBanner = noop;
function boot(ok) {
  state.tradeSessions = new Map();
  readable = ok;
  loadPendingTrades();
  return [...state.tradeSessions.values()].flatMap(({scope, receipts}) =>
    receipts.map(receipt => ({scope, receipt})));
}
function emit(value) { process.stdout.write(JSON.stringify(value)); }
"""
    result = subprocess.run(["node", "-e", "\n".join(declarations) + harness + scenario],
                            input=json.dumps({"key": TAB, **data}), check=True, text=True,
                            capture_output=True)
    return json.loads(result.stdout)


def entry(scope, **fields):
    return {"scope": json.dumps(scope, separators=(",", ":")), "receipt": fields}


class TraderReload(unittest.TestCase):
    def check_lean(self, program):
        build_lean_modules("SoraSwap.TraderReloadExamples")
        imports = """import SoraSwap.TraderReloadExamples
open SoraSwap SoraSwap.StorageHistory SoraSwap.TraderReload SoraSwap.TraderReloadExamples
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=imports + program, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_repeated_load_and_normalization(self):
        value = "b" * 64
        hashed = entry(ALICE, label="Not a trade", hash=value, startedAtMs=12, outcome="Applied",
                       request="fixture-only", restored=False, note="discard this")
        first = entry(BOB, label="Sell Quote", startedAtMs=8640000000000000)
        second = entry(ALICE, label="Buy Quote", startedAtMs=1)
        rows = [hashed, first, second, hashed]
        rows += [entry(BOB, label="Buy Quote", hash=h, startedAtMs=12) for h in
                 ["0" * 64, "B" * 64, value[1:], value + "0", "g" * 64, ""]]
        rows += [entry(ALICE, startedAtMs=t) for t in [-1, 0, 1.5, 8640000000000001]]
        restored, saved, again, rewritten = run_trader("""
const restored = boot(true);
persistPendingTrades();
const saved = JSON.parse(tab);
const again = boot(true);
persistPendingTrades();
emit([restored, saved, again, JSON.parse(tab)]);
""", {"rows": rows})
        clean = entry(ALICE, hash=value, label="Trade")
        marked = entry(ALICE, hash=value, label="Trade", restored=True)
        self.assertEqual(restored, [marked, second, marked, first])
        self.assertEqual(saved, [clean, second, clean, first])
        self.assertEqual((restored, saved), (again, rewritten))
        self.check_lean(f"""
def originalRows : List Row := {lean_rows(rows)}
def fromJS : List Row := {lean_rows(saved)}
example : pack (load labels originalRows) = fromJS ∧ pack (load labels fromJS) = fromJS := by
  decide +kernel
""")

    def test_failed_removal_then_retry(self):
        def simulate(detail):
            return run_trader("""
const visits = [boot(true)];
const scope = input.row.scope;
state.tradeSessions.set(scope, {scope, receipts: [input.row.receipt]});
persistPendingTrades();
visits.push(boot(false));
clearTraderState();
visits.push(boot(true));
clearTraderState();
visits.push(boot(true));
emit([visits, attempts, tab]);
""", {"rows": [], "fail": True,
      "row": entry(ALICE, label="Sell Quote", startedAtMs=12, request=detail)})

        visits, attempts, final = simulate("hidden input")
        self.assertEqual([visits, attempts, final], simulate("replacement input"))
        self.assertEqual(visits, [[], [], [entry(ALICE, label="Sell Quote", startedAtMs=12)], []])
        self.assertEqual([key for key, _ in attempts].count(TAB), 3)
        self.assertIsNone(final)
        loaded = ", ".join(lean_rows(rows) for rows in visits)
        accepted = json.dumps([ok for _, ok in attempts])
        self.check_lean(f"""
example :
    let result := history config empty (visits "hidden input")
    result.1.map (fun b => pack b.sessions) = [{loaded}] ∧
    result.2.log.map StorageFailures.Attempt.accepted = {accepted} ∧
    result.2.store (.tab Privacy.Source.sessionKey) = none := by decide +kernel
""")


if __name__ == "__main__":
    unittest.main()
