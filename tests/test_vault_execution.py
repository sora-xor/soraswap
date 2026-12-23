"""Compare VaultExecution with independent integer ledger and request updates."""
import json
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_vault_execution as proof
from lean_test_support import build_lean_modules

UNIT = 10**28


class Case(NamedTuple):
    scale: int = 2
    q: int = 2 * UNIT
    caller: int = 1
    status: int = 0  # absent, waiting, paid, ready
    owner: int = 1
    due: int = 41
    delay: int = 3
    deny: int = 0  # transfer, mint or burn denied by the host
    closed: int = 0


def examples():
    c = Case()
    for scale in (0, 1, 6, 18, 27, 28):
        tick = 10 ** (28 - scale)
        for q in sorted({0, 1, tick - 1, tick, tick + 1, 8 * UNIT, 8 * UNIT + tick, 12 * UNIT, 18 * UNIT}):
            yield c._replace(scale=scale, q=q)
    for caller in (0, 1, 2):
        for delay in (0, 1, 1000000):
            yield c._replace(caller=caller, delay=delay, q=UNIT)
        for owner in (caller, (caller + 1) % 3):
            for status, due in ((1, 39), (1, 40), (1, 41), (2, 40), (3, 39), (3, 40)):
                yield c._replace(caller=caller, status=status, owner=owner, due=due, q=UNIT)
    for deny in (1, 2, 3):
        yield c._replace(deny=deny)
        yield c._replace(deny=deny, status=1, due=40)
    yield c._replace(closed=1)


def reference(c):
    # Accounts 0, 1 and 2 are custody and two holders. Request 1 always
    # belongs to the second holder and must survive all calls on ID 0.
    records = [[c.owner, 2 * UNIT, c.due, c.status] if c.status else [0] * 4,
               [2, UNIT, 45, 1]]
    base = [16 * UNIT, 17 * UNIT, 2 * UNIT]
    shares = [3 * UNIT, 8 * UNIT, UNIT]
    a, q = c.caller, c.q
    aligned = q % (10 ** (28 - c.scale)) == 0

    def snapshot(event, cash, tokens, record):
        pending = sum(r[1] for r in (record, records[1]) if r[3] in (1, 3))
        return (event + [sum(tokens), sum(tokens), pending, 40, c.delay, sum(cash), sum(tokens)]
                + cash + tokens + record + records[1])

    def run(action):
        cash, tokens = base.copy(), shares.copy()
        record = records[0].copy()
        amount = q
        if action == 1:
            if not aligned or not 0 < q <= cash[a] or a == 0 or c.closed or c.deny in (1, 2):
                return []
            cash[a] -= q
            cash[0] += q
            tokens[a] += q
        elif action == 2:
            if c.status or not aligned or not 0 < q <= tokens[a] or c.deny == 3:
                return []
            tokens[a] -= q
            record = [a, q, 40 + c.delay, 1]
        else:
            if c.owner != a or c.status not in (1, 3) or c.due > 40 or c.deny == 1:
                return []
            amount = record[1]
            cash[0] -= amount
            cash[a] += amount
            record[3] = 2
        return snapshot([action, a, 0, amount], cash, tokens, record)

    rejected = snapshot([0], base, shares, records[0])
    return [run(i) or rejected for i in (1, 2, 3)]


PROGRAM = """
import SoraSwap.VaultExecution
open SoraSwap SoraSwap.Vault SoraSwap.VaultExecution SoraSwap.VaultExecution.Projection

def unitAmount : Nat := 10^28

def eventFields : Event 3 2 → List Nat
  | .deposit a q => [1, a.val, 0, q]
  | .request a i q => [2, a.val, i.val, q]
  | .claim a i q => [3, a.val, i.val, q]
  | _ => [999]

def recordFields (s : State 3 2) (i : Fin 2) : List Nat :=
  match s.request i with
  | none => [0, 0, 0, 0]
  | some r =>
    let status := match s.status i with
      | .waiting => 1
      | .paid => 2
      | .ready => 3
    [r.owner.val, r.amount, r.due, status]

def snapshot (s : State 3 2) : List Nat :=
  let l := s.ledger
  [s.assets, s.shares, s.pending, s.slot, s.delay, l.supply 7, l.supply 8,
    l.balance 7 0, l.balance 7 1, l.balance 7 2, l.balance 8 0, l.balance 8 1, l.balance 8 2] ++
    recordFields s 0 ++ recordFields s 1

def evaluate (scale : Fin 29) (q : Nat) (a : Fin 3) (status : Nat) (owner : Fin 3)
    (due delay deny closed : Nat) : List (List Nat) :=
  let c : Config 3 := ⟨7, 8, by decide, 0, 2, delay != 0, scale⟩
  let u := unitAmount
  let l : Ledger.State 3 := {
    policy := fun x => if x == 7 || closed != 0 then .closed else .unlimited
    supply := fun x => (if x == 7 then 35 else if x == 8 then 12 else 0) * u
    balance := fun x i =>
      (if x == 7 then (if i == 0 then 16 else if i == 1 then 17 else 2)
       else if x == 8 then (if i == 0 then 3 else if i == 1 then 8 else 1) else 0) * u }
  let s : State 3 2 := {
    ledger := l, assets := 12*u, shares := 12*u, slot := 40, delay := delay
    pending := if status == 1 || status == 3 then 3*u else u
    request := fun i => if i == 1 then some ⟨2,u,45⟩ else
      if status == 0 then none else some ⟨owner,2*u,due⟩
    status := fun i => if i == 1 then .waiting else
      if status == 2 then .paid else if status == 3 then .ready else .waiting }
  let auth : Ledger.Admit 3 := fun _ op => match op.action with
    | .transfer _ _ amount => deny != 1 && amount % quantum c == 0
    | .mint .. => deny != 2
    | .burn .. => deny != 3
    | _ => false
  [.deposit q, .request 0 q, .claim 0].map fun call =>
    let after := snapshot (commit c auth s a call)
    match execute c auth s a call with
    | none => 0 :: after
    | some (e,t) => if after == snapshot t then eventFields e ++ after else [999]
"""


class VaultExecution(unittest.TestCase):
    def test_replay_uses_only_complete_vault_calls(self):
        build_lean_modules("SoraSwap.VaultJournal")
        program = PROGRAM.replace("import SoraSwap.VaultExecution", "import SoraSwap.VaultJournal") + """
open SoraSwap.VaultJournal

def fields (op : Ledger.Op 3) : List Nat :=
  match op.action with
  | .transfer a b q => [op.asset,1,a.val,b.val,q]
  | .mint a q => [op.asset,2,a.val,q]
  | .burn a q => [op.asset,3,a.val,q]
  | _ => [999]

def exampleLog : List (List (List Nat)) :=
  let roots : Roots := ⟨⟨"vaults.manager.deposit", true, .assetOps,
      .both (.write .transfer) (.write .mint)⟩,
    ⟨"vaults.manager.request_redeem",true,.assetOps,.write .burn⟩,
    ⟨"vaults.manager.claim_redeem",true,.assetOps,.write .transfer⟩⟩
  let c : Config 3 := ⟨7,8,by decide,0,2,true,28⟩
  let l : Ledger.State 3 := {
    policy := fun x => if x == 7 then .closed else .unlimited
    supply := fun x => if x == 7 then 20 else 0
    balance := fun x i => if x == 7 && i == 1 then 20 else 0 }
  let yes : Ledger.Admit 3 := fun _ _ => true
  let noMint : Ledger.Admit 3 := fun _ op => match op.action with
    | .mint .. => false
    | _ => true
  let xs : List (Attempt 3 2) := [
    ⟨0,1,noMint,none,.deposit 9⟩, ⟨0,1,yes,none,.deposit 7⟩,
    ⟨0,1,yes,none,.request 0 5⟩, ⟨0,1,yes,none,.claim 0⟩,
    ⟨1,2,yes,none,.claim 0⟩, ⟨0,1,(fun _ _ => false),none,.claim 0⟩,
    ⟨0,1,yes,none,.claim 0⟩, ⟨1,1,yes,none,.claim 0⟩]
  let out := process roots c (initial c l 40) xs
  let journal := SignedHistory.log l out.calls
  let replay := AssetReplay.replay l (out.journal.map SignedHistory.Row.drop)
  [out.calls.map (fun x => [x.inv.ops.length]),
   out.journal.map (fun row => fields row.op),journal.map (fun row => fields row.op),
   [snapshot out.state], [match replay with
      | some t => snapshot {out.state with ledger := t}
      | none => []]]

#eval exampleLog
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True, input=program)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        proposed, posted, journal, final, replay = json.loads(result.stdout)
        self.assertEqual(proposed, [[i] for i in (2, 2, 1, 0, 0, 1, 1, 0)])
        self.assertEqual(posted, [[7, 1, 1, 0, 7], [8, 2, 1, 7], [8, 3, 1, 5], [7, 1, 0, 1, 5]])
        self.assertEqual(journal, posted)
        self.assertEqual(final, [[2, 2, 0, 42, 1, 20, 2, 2, 18, 0, 0, 2, 0,
                                  1, 5, 41, 2, 0, 0, 0, 0]])
        self.assertEqual(replay, final)

    def test_mature_claims_in_either_order_without_ticks(self):
        build_lean_modules("SoraSwap.VaultRelease")
        program = PROGRAM.replace("import SoraSwap.VaultExecution", "import SoraSwap.VaultRelease") + """
def exercise (reverse : Bool) : List (List Nat) :=
  let c : Config 3 := ⟨7,8,by decide,0,2,true,28⟩
  let l : Ledger.State 3 := {
    policy := fun x => if x == 7 then .closed else .unlimited
    supply := fun x => if x == 7 then 10 else 0
    balance := fun x i => if x != 7 || i == 0 then 0 else if i == 1 then 4 else 6 }
  let yes : Ledger.Admit 3 := fun _ _ => true
  let no : Ledger.Admit 3 := fun _ _ => false
  let start : State 3 2 := initial c l 40
  let a := commit c yes start 1 (.deposit 4)
  let b := commit c yes a 2 (.deposit 6)
  let r := commit c yes b 1 (.request 0 4)
  let s := commit c yes r 2 (.request 1 6)
  let early := commit c yes s 1 (.claim 0)
  let due := { early with slot := 41, delay := 50 }
  let wrong := commit c yes due 2 (.claim 0)
  let denied := commit c no wrong 1 (.claim 0)
  let paid := if reverse then commit c yes denied 2 (.claim 1) else commit c yes denied 1 (.claim 0)
  let both := if reverse then commit c yes paid 1 (.claim 0) else commit c yes paid 2 (.claim 1)
  let again := commit c yes (commit c yes both 1 (.claim 0)) 2 (.claim 1)
  [s,early,due,wrong,denied,paid,both,again].map snapshot

#eval [exercise false,exercise true]
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True, input=program)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for reverse, states in zip((False, True), json.loads(result.stdout), strict=True):
            with self.subTest(reverse=reverse):
                opened, early, due, wrong, denied, first, both, replay = states
                # The delay change applies only to future requests. The two
                # outstanding burns keep their original due slot and amounts.
                self.assertEqual(opened, [0, 0, 10, 40, 1, 10, 0, 10, 0, 0, 0, 0, 0,
                                          1, 4, 41, 1, 2, 6, 41, 1])
                self.assertEqual(early, opened)
                self.assertEqual(due, opened[:3] + [41, 50] + opened[5:])
                self.assertEqual(wrong, due)
                self.assertEqual(denied, due)
                expected = due.copy()
                amount, index, status = (6, 9, 20) if reverse else (4, 8, 16)
                expected[2] -= amount
                expected[7] -= amount
                expected[index] = amount
                expected[status] = 2
                self.assertEqual(first, expected)
                self.assertEqual(both, [0, 0, 0, 41, 50, 10, 0, 0, 4, 6, 0, 0, 0,
                                        1, 4, 41, 2, 2, 6, 41, 2])
                self.assertEqual(replay, both)

    def test_three_calls_against_balances_and_records(self):
        build_lean_modules("SoraSwap.VaultExecution")
        cases = list(examples())
        program = PROGRAM + "#eval [\n" + ",\n".join(
            "evaluate " + " ".join(map(str, case)) for case in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True, input=program)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, actual in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(actual, reference(case))

    def test_contract_guards_and_effects(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        changes = [
            ("", "DEFAULT_REDEEM_DELAY_SLOTS = 1;", "DEFAULT_REDEEM_DELAY_SLOTS = 0;"),
            ("", "MAX_REDEEM_DELAY_SLOTS = 1000000", "MAX_REDEEM_DELAY_SLOTS = 1000001"),
            ("hajimari", "NextRequestIndex = 1;", "NextRequestIndex = 0;"),
            ("hajimari", "VaultLifecycleCursor = 1;", "VaultLifecycleCursor = 2;"),
            ("hajimari", "__enabled: false;", "__enabled: true;"),
            ("configure_trigger_lifecycle", "max_items_per_tick <= 16", "max_items_per_tick <= 17"),
            ("configure_trigger_lifecycle", "enabled: enabled == 1", "enabled: enabled == 0"),
            ("configure_trigger_lifecycle", "+ cadence_slots", "+ 1"),
            ("register_vault", "authorize(Admin)", "authorize(anyone)"),
            ("register_vault", "!VaultByShareAsset.contains", "VaultByShareAsset.contains"),
            ("register_vault", "share_asset != underlying_asset", "share_asset == underlying_asset"),
            ("register_vault", "UnderlyingAssetVaultCount.get(key: share_asset)",
             "UnderlyingAssetVaultCount.get(key: underlying_asset)"),
            ("register_vault", "VaultPendingAssets[vault_id] = 0;", "VaultPendingAssets[vault_id] = 1;"),
            ("register_vault", "VaultCustodyAccount[vault_id] = custody_account;",
             "VaultCustodyAccount[vault_id] = context::authority();"),
            ("assert_vault_exists", "VaultOwner.contains", "RequestOwner.contains"),
            ("assert_request_owner", "RequestOwner.contains", "RequestVault.contains"),
            ("assert_request_owner", "owner == context::authority()", "owner != context::authority()"),
            ("redeem_delay", "== 0", "!= 0"),
            ("redeem_delay", "default: DEFAULT_REDEEM_DELAY_SLOTS", "default: 0"),
            ("set_redeem_delay", "authorize(Admin)", "authorize(anyone)"),
            ("set_redeem_delay", "delay_slots >= 1", "delay_slots >= 0"),
            ("configure_trigger_lifecycle", "VaultLifecycleEnabled = enabled;",
             "VaultLifecycleEnabled = enabled; RequestStatus[request_id] = 3;"),
            ("configure_trigger_lifecycle", "VaultLifecycleEnabled = enabled;",
             "VaultLifecycleEnabled = enabled; ledger::asset::mint();"),
            ("deposit", "who == custody && coin == underlying", "who == custody && coin == share_asset"),
            ("deposit", "+ (coin == share_asset ? amount : 0)", "- (coin == share_asset ? amount : 0)"),
            ("deposit", "amount : 0) ||", "amount : 0) &&"),
            ("deposit", "amount > 0", "amount >= 0"),
            ("deposit", "context::authority() != custody_account", "context::authority() == custody_account"),
            ("deposit", "destination: custody_account", "destination: context::authority()"),
            ("deposit", "asset_definition: underlying_asset", "asset_definition: share_asset"),
            ("deposit", "amount: amount", "amount: 1"),
            ("deposit", "account: context::authority()", "account: custody_account"),
            ("deposit", "asset_definition: share_asset", "asset_definition: underlying_asset"),
            ("deposit", "+ amount;", "- amount;"),
            ("request_redeem", "- (who == context::authority()", "+ (who == context::authority()"),
            ("request_redeem", "- (coin == share_asset ? shares : 0)", "+ (coin == share_asset ? shares : 0)"),
            ("request_redeem", "!RequestOwner.contains", "RequestOwner.contains"),
            ("request_redeem", "shares > 0", "shares >= 0"),
            ("request_redeem", "total_shares >= shares", "total_shares > shares"),
            ("request_redeem", "asset_definition(underlying)", "asset_definition(share_asset)"),
            ("request_redeem", "unwrap_or(28)", "unwrap_or(18)"),
            ("request_redeem", "divisor: 1", "divisor: 10"),
            ("request_redeem", "Rounding::floor", "Rounding::ceil"),
            ("request_redeem", "== shares,", "<= shares,"),
            ("request_redeem", "account: context::authority()", "account: custody_account"),
            ("request_redeem", "amount: shares", "amount: total_shares"),
            ("request_redeem", "total_shares - shares", "total_shares + shares"),
            ("request_redeem", "+ shares;", "- shares;"),
            ("request_redeem", "RequestOwner[request_id]", "RequestOwner[vault_id]"),
            ("request_redeem", "RequestVault[request_id] = vault_id", "RequestVault[request_id] = request_id"),
            ("request_redeem", "RequestShares[request_id] = shares", "RequestShares[request_id] = total_shares"),
            ("request_redeem", "+ redeem_delay", "- redeem_delay"),
            ("request_redeem", "RequestStatus[request_id] = 1", "RequestStatus[request_id] = 3"),
            ("claim_redeem", "assert_request_owner(request_id: request_id);", ""),
            ("claim_redeem", "status == 3", "status == 2"),
            ("claim_redeem", "if status == 1", "if status == 3"),
            ("claim_redeem", ">= RequestClaimSlot", "> RequestClaimSlot"),
            ("claim_redeem", "RequestVault.contains", "RequestOwner.contains"),
            ("claim_redeem", "old(RequestShares.get", "old(VaultTotalShares.get"),
            ("claim_redeem", "let shares = RequestShares.get", "let shares = VaultTotalShares.get"),
            ("claim_redeem", "who == custody && coin == underlying", "who != custody && coin == underlying"),
            ("claim_redeem", "source: custody_account", "source: context::authority()"),
            ("claim_redeem", "destination: context::authority()", "destination: custody_account"),
            ("claim_redeem", "amount: shares", "amount: 1"),
            ("claim_redeem", "- shares;", "+ shares;"),
            ("claim_redeem", "RequestStatus[request_id] = 2", "RequestStatus[request_id] = 1"),
            ("native_lifecycle_tick", "authorize(Entry)", "authorize(anyone)"),
            ("native_lifecycle_tick", "current_slot >= RequestClaimSlot", "current_slot <= RequestClaimSlot"),
            ("native_lifecycle_tick", "RequestStatus[request_id] = 3", "RequestStatus[request_id] = 2"),
        ]
        for fn in ("deposit", "request_redeem", "claim_redeem"):
            changes.append((fn, "authorize(AssetOps)", "authorize(anyone)"))
        for name, old, new in changes:
            with self.subTest(function=name, fragment=old):
                anchor = "hajimari(" if name == "hajimari" else ("fn " + name + "(" if name else "seiyaku")
                start, marker, tail = source.partition(anchor)
                self.assertIn(old, tail.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(start + marker + tail.replace(old, new, 1), model)

    def test_model_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        self.assertIn("s.slot - s.delay", proof.project(source.replace("+ redeem_delay", "- redeem_delay")))
        for old, new in (
            ("q > 0", "q ≥ 0"),
            ("a ≠ c.custody", "a = c.custody"),
            ("transfer a c.custody q", "transfer c.custody a q"),
            ("Ledger.step auth mid", "Ledger.step auth s.ledger"),
            ("c.share, .mint", "c.underlying, .mint"),
            ("s.assets + q", "s.assets - q"),
            ("s.request id |>.isNone", "s.request id |>.isSome"),
            ("q / quantum c * quantum c", "q"),
            ("s.shares ≥ q", "s.shares > q"),
            ("c.share, .burn", "c.underlying, .burn"),
            ("s.pending + q", "s.pending - q"),
            ("s.slot + s.delay", "s.slot"),
            ("if i = id then some", "if i ≠ id then some"),
            ("r.owner = a", "r.owner ≠ a"),
            ("s.status id = .ready", "s.status id = .paid"),
            ("s.slot ≥ r.due", "s.slot > r.due"),
            ("transfer c.custody a r.amount", "transfer a c.custody r.amount"),
            ("pending := s.pending - r.amount", "pending := s.pending"),
            ("then .paid else", "then .waiting else"),
            ("((execute c auth s a call).map Prod.snd).getD s", "s"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
