# SPDX-License-Identifier: Apache-2.0
"""Compare N3xExecution with exact rational quotes and atomic wallet updates."""
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
UNIT = 10**28
CAP = 10**46 * UNIT
VAULT, ALICE, BOB, OWNER = range(4)
TOKEN = 4
TRANSFER, MINT, BURN = 1, 2, 3


@dataclass(frozen=True)
class Call:
    method: str
    args: tuple[int, ...]
    actor: int
    role: bool = True
    initialized: bool = True
    missing: int = 0  # definition lookup fails for this asset
    deny: int = 0  # 1..3 deny the given transfer asset, 4 denies mint, 5 denies burn


def deposit(a, b, c, actor=ALICE, **kw):
    return Call("deposit", (a, b, c), actor, **kw)


def burn(q, actor=ALICE, **kw):
    return Call("burn", (q,), actor, **kw)


def claim(recipient=BOB, actor=OWNER, **kw):
    return Call("claimFees", (recipient,), actor, **kw)


def tolerance(bps, actor=OWNER, **kw):
    return Call("tolerance", (bps,), actor, **kw)


@dataclass(frozen=True)
class Scenario:
    name: str
    calls: list[Call]
    targets: tuple[int, int, int] = (5000, 2500, 2500)
    rates: tuple[int, int] = (0, 0)
    assets: tuple[int, int, int] = (1, 2, 3)
    scales: tuple[int, int, int, int] = (0, 0, 0, 0)
    wallet: int = 10_000 * UNIT
    once: bool = False


def scenarios():
    u = UNIT
    buy = (2*u, u, u)
    yield Scenario("zero payout", [
        burn(u), deposit(*buy), burn(u), burn(4*u), burn(u)])
    yield Scenario("admission", [
        deposit(*buy, initialized=False), deposit(*buy, role=False), deposit(*buy, actor=VAULT),
        *(deposit(*buy, missing=a) for a in range(1, 5)),
        deposit(*buy, deny=3), deposit(*buy, deny=4), deposit(*buy),
        burn(0), burn(5*u), burn(4*u, role=False), burn(4*u, initialized=False),
        burn(4*u, actor=BOB), burn(4*u, actor=VAULT), burn(4*u, deny=5),
        *(burn(4*u, missing=a) for a in range(1, 5)),
        burn(4*u, deny=3), burn(4*u)])
    yield Scenario("fees", [
        claim(), deposit(160*u, 80*u, 80*u), burn(140*u),
        claim(actor=ALICE), claim(role=False), claim(initialized=False), claim(VAULT),
        claim(deny=3), claim(missing=4), claim(), burn(140*u), claim(OWNER), claim(OWNER)],
        rates=(1250, 1000))
    yield Scenario("tolerance", [
        deposit(u, 0, 0), tolerance(5000, actor=BOB), tolerance(5000, role=False),
        tolerance(5000, initialized=False), tolerance(-1), tolerance(10001),
        tolerance(4999), deposit(u, 0, 0), tolerance(5000), deposit(u, 0, 0),
        tolerance(0), deposit(2*u, 0, 0), deposit(0, u, 0), deposit(u, 0, 0),
        deposit(0, 0, u), tolerance(10000), deposit(0, 0, u, actor=BOB), burn(u, actor=BOB)])
    yield Scenario("repeated legs", [
        # The last transfer would exceed the wallet despite each individual leg fitting.
        deposit(*buy), tolerance(10000), deposit(u, u, u), burn(3*u)],
        assets=(1, 1, 1), wallet=3*u)
    yield Scenario("repeated fee transfers", [
        tolerance(0), deposit(80*u, 80*u, 160*u), burn(140*u),
        # Two identical payments to Alice precede denial of the final leg.
        # Retry to Bob, then attempt a second claim before further accrual.
        claim(ALICE, deny=3), claim(BOB), claim(BOB), burn(140*u), claim(OWNER)],
        targets=(2500, 2500, 5000), assets=(1, 1, 3), rates=(1250, 1000))
    yield Scenario("mixed ticks", [
        tolerance(10000), deposit(1, 9, 100), deposit(1, 10, 99), deposit(89, 10, 0),
        deposit(91, 10, 100), burn(1), burn(100), burn(100)],
        scales=(28, 27, 26, 26))
    yield Scenario("per-leg flooring", [
        tolerance(10000), deposit(3*u + 13, 2*u + 10, 7*u), burn(u//10), claim(),
        burn(2*u), claim(ALICE), claim()], scales=(28, 27, 0, 1), rates=(3333, 2701))
    yield Scenario("maximum fee", [
        tolerance(1), deposit(10_000*u, 5000*u, 5000*u), burn(3*u), claim()],
        rates=(9999, 9999), targets=(3333, 3333, 3334))
    yield Scenario("cap", [
        deposit(CAP + 1, 0, 0), deposit(CAP, 0, 0), deposit(1, 0, 0), burn(CAP)],
        targets=(10000, 0, 0), scales=(28,)*4, wallet=CAP + u)
    yield Scenario("gross cap before fee", [
        deposit(CAP + 1, 0, 0), deposit(CAP, 0, 0), claim()],
        targets=(10000, 0, 0), rates=(5000, 0), scales=(28,)*4, wallet=CAP + u)
    yield Scenario("single issuance", [
        deposit(*buy, deny=4), deposit(*buy), burn(4*u), deposit(*buy)], once=True)
    for values in [(-1, 1, 10000), (1, -1, 10000), (10000, 1, -1), (0, 0, 0), (9999, 1, 1)]:
        yield Scenario(f"invalid target {values}", [deposit(*buy)], targets=values)
    for rates in [(-1, 0), (0, -1), (10000, 0), (0, 10000)]:
        yield Scenario(f"invalid fee {rates}", [deposit(*buy)], rates=rates)


def floor_tick(value, tick):
    return (value // tick) * tick


class Oracle:
    def __init__(self, case):
        self.ticks = [10**(28 - scale) for scale in case.scales]
        self.reserve = [0, 0, 0]
        self.basket = [0, 0, 0]
        self.total = self.mint_fees = self.redeem_fees = self.tolerance = 0
        self.policy = {1: 0, 2: 0, 3: 0, TOKEN: 1 if case.once else 2}
        self.accounts = {a: [2*UNIT, case.wallet, case.wallet, 0] for a in (1, 2, 3)}
        self.accounts[TOKEN] = [0]*4

    def snapshot(self):
        state = [self.total, self.mint_fees, self.redeem_fees, self.tolerance]
        for amount, fee in zip(self.basket, self.reserve):
            state.extend([amount, fee, amount + fee])
        for coin, balances in self.accounts.items():
            state.extend([self.policy[coin], sum(balances), *balances])
        return state

    def plan(self, case, call):
        # Return public quote, proposed postings (None for local rejection)
        # and optional result. Mutate a candidate state, isolated until commit.
        user, args = call.actor, call.args
        rate, redemption_rate = (Fraction(n, 10000) for n in case.rates)
        rejected = [], None, []
        if not call.initialized:
            return rejected

        def transfers(src, dst, amounts):
            return [[coin, TRANSFER, src, dst, q] for coin, q in zip(case.assets, amounts) if q]

        def fees(amounts, fraction):
            return [floor_tick(q * fraction, t) for q, t in zip(amounts, self.ticks)]

        if call.method in ("claimFees", "tolerance"):
            if not call.role or user != OWNER:
                return rejected
            if call.method == "tolerance":
                if not 0 <= args[0] <= 10000:
                    return rejected
                self.tolerance = args[0]
                return [], [], []
            if not sum(self.reserve) or args[0] == VAULT:
                return rejected
            amount, self.reserve = self.reserve, [0, 0, 0]
            return [], transfers(VAULT, args[0], amount), [sum(amount)]

        if call.missing in (*case.assets, TOKEN):
            return rejected
        if call.method == "deposit":
            if max(args) > CAP or any(q % tick for q, tick in zip(args, self.ticks)):
                return rejected
            charges = fees(args, rate)
            net = [q - f for q, f in zip(args, charges)]
            after = [b + n for b, n in zip(self.basket, net)]

            def gap(basket):
                if sum(basket) == 0:
                    return 0
                return max(abs(Fraction(q * 10000, sum(basket)) - target)
                           for q, target in zip(basket, case.targets))

            if sum(after) > CAP or gap(after) > max(self.tolerance, gap(self.basket)):
                return rejected
            amount = floor_tick(sum(net), self.ticks[3])
            quote = [amount]
            self.basket = after
            self.mint_fees += sum(charges)
            self.total += amount
            ops = transfers(user, VAULT, args) + [[TOKEN, MINT, 4, user, amount]]
        else:
            q = args[0]
            if not 0 < q <= self.total or q % self.ticks[3]:
                return rejected
            gross = [floor_tick(b * Fraction(q, self.total), t) for b, t in zip(self.basket, self.ticks)]
            charges = fees(gross, redemption_rate)
            net = [g - f for g, f in zip(gross, charges)]
            amount = sum(net)
            quote = [amount, *net]
            self.basket = [b - g for b, g in zip(self.basket, gross)]
            self.redeem_fees += sum(charges)
            self.total -= q
            ops = [[TOKEN, BURN, user, 4, q]] + transfers(VAULT, user, net)
        self.reserve = [f + c for f, c in zip(self.reserve, charges)]
        if not call.role or user == VAULT or amount == 0:
            return quote, None, []
        return quote, ops, [amount]

    def post(self, ops, deny):
        for coin, kind, src, dst, amount in ops:
            if deny == {TRANSFER: coin, MINT: 4, BURN: 5}[kind]:
                return False
            balances = self.accounts[coin]
            if kind == MINT:
                if self.policy[coin] == 0:
                    return False
                if self.policy[coin] == 1:
                    self.policy[coin] = 0
            elif balances[src] < amount:
                return False
            else:
                balances[src] -= amount
            if kind != BURN:
                balances[dst] += amount
        return True


def reference(case):
    if min(case.targets) < 0 or sum(case.targets) != 10000 or not all(0 <= r < 10000 for r in case.rates):
        return []
    state = Oracle(case)
    rows = [[[OWNER, *case.targets, *case.rates], state.snapshot()]]
    for call in case.calls:
        candidate = deepcopy(state)
        quote, ops, result = candidate.plan(case, call)
        ok = ops is not None and candidate.post(ops, call.deny)
        if ok:
            state = candidate
        rows.append([[int(ops is not None), int(ok)], quote, result if ok else [],
                     state.snapshot(), *(ops or []), [], *(ops if ok else [])])
    return rows


PROGRAM = """
import Lean
import SoraSwap.N3xJournal
open SoraSwap SoraSwap.N3xExecution.Projection

structure Attempt where
  input : Input 4
  actor : Fin 4
  role : Bool
  initialized : Bool
  missing : Nat
  deny : Nat

def contextOf (a : Attempt) : Context 4 where
  actor := a.actor
  initialized := a.initialized
  assetOps := a.role
  readable := fun coin => coin != a.missing
  auth := fun _ op => match op.action with
    | .transfer .. => a.deny != op.asset
    | .mint .. => a.deny != 4
    | .burn .. => a.deny != 5
    | _ => false

def ledgerFields (l : Ledger.State 4) :=
  [1,2,3,4].flatMap fun coin =>
    let policy := match l.policy coin with
      | .closed => 0 | .once => 1 | .unlimited => 2 | .absent => 3
    [policy, l.supply coin] ++ (List.finRange 4).map (l.balance coin)

def snapshot (book : Book) (l : Ledger.State 4) :=
  let b := book.basket
  [b.total, book.mintFees, book.redeemFees, book.tolerance] ++
    [b.a, b.b, b.c].flatMap (fun x => [x.basket, x.fees, x.custody]) ++ ledgerFields l

def fields (op : Ledger.Op 4) : List Nat :=
  match op.action with
  | .transfer a b q => [op.asset,1,a.val,b.val,q]
  | .mint a q => [op.asset,2,4,a.val,q]
  | .burn a q => [op.asset,3,a.val,4,q]
  | _ => [999]

def viewQuote (c : Config 4) (ctx : Context 4) (b : Book) : Input 4 → List Nat
  | .deposit x y z => (quoteMint c ctx b x y z).toList
  | .burn q =>
    match quoteRedeem c ctx b q, quoteAssets c ctx b q with
    | some total, some (x,y,z) => [total,x,y,z]
    | none, none => []
    | _, _ => [999]
  | _ => []

def history (c : Config 4) (b : Book) (l : Ledger.State 4) :
    List Attempt → List (List (List Nat))
  | [] => []
  | a :: xs =>
    let ctx := contextOf a
    let proposed := prepare c ctx b a.input
    let accepted := execute c ctx b l a.input
    let (plan, after) := commit c ctx b l a.input
    let row := [[proposed.isSome.toNat, accepted.isSome.toNat], viewQuote c ctx b a.input,
        plan.result.toList, snapshot plan.book after] ++
      proposed.toList.flatMap (fun p => p.ops.map fields) ++ [[]] ++ plan.ops.map fields
    row :: history c plan.book after xs

def entry (key : N3xJournal.Key) : AssetAccess.Entry :=
  let plan : AssetAccess.Plan := match key with
    | .deposit => .both (.write .transfer) (.write .mint)
    | .burn => .both (.write .burn) (.write .transfer)
    | .fees => .write .transfer
    | .tolerance => .none
  ⟨N3xJournal.name key, true, .assetOps, plan⟩

example : N3xJournal.complete [entry .deposit, entry .burn, entry .fees, entry .tolerance] := by
  decide +kernel

def journal (c : Config 4) (l : Ledger.State 4) (calls : List Attempt) : Lean.Json :=
  let attempts : List (N3xJournal.Attempt 4) := calls.map fun a => ⟨contextOf a, a.input, none⟩
  let out := N3xJournal.process entry c emptyBook l attempts
  let posted := fun (r : SignedHistory.Row 4) => (r.entry.name, fields r.op)
  let played := AssetReplay.replay l (out.journal.map SignedHistory.Row.drop)
  Lean.Json.mkObj [
    ("proposed", Lean.toJson (out.calls.map fun x => (x.inv.entry.name, x.inv.ops.map fields))),
    ("posted", Lean.toJson (out.journal.map posted)),
    ("logged", Lean.toJson ((SignedHistory.log l out.calls).map posted)),
    ("paid", Lean.toJson out.paid),
    ("disbursed", Lean.toJson (N3xJournal.disbursed c.hub.vault out.journal)),
    ("snapshot", Lean.toJson (snapshot out.book out.ledger)),
    ("replay", Lean.toJson (played.map ledgerFields))]

def runCase (a b c : Nat) (u : N3x.Ticks) (x y z mint redeem : Int)
    (wallet : Nat) (onceOnly : Bool) (calls : List Attempt) :=
  let surplus := fun (coin : Nat) => if coin == 4 then 0 else 2*10^28
  let h : N3xLedger.Hub 4 := ⟨u,a,b,c,4,0,surplus⟩
  let l : Ledger.State 4 := {
    policy := fun coin => if coin != 4 then .closed else if onceOnly then .once else .unlimited
    supply := fun coin => if coin == 4 then 0 else 2*wallet + surplus coin
    balance := fun coin i =>
      if coin == 4 || i == 3 then 0 else if i == 0 then surplus coin else wallet }
  match configure h 3 x y z mint redeem with
  | none => ([], Lean.Json.null)
  | some conf =>
    ([[conf.owner.val,conf.target.a,conf.target.b,conf.target.c,conf.mintBps,conf.redeemBps],
      snapshot emptyBook l] :: history conf emptyBook l calls, journal conf l calls)
"""


def to_lean(case):
    def number(n):
        return f"({n})" if n < 0 else str(n)

    calls = []
    for call in case.calls:
        args = " ".join(map(number, call.args))
        calls.append(f"⟨.{call.method} {args},{call.actor},{str(call.role).lower()},"
                     f"{str(call.initialized).lower()},{call.missing},{call.deny}⟩")
    ticks = ",".join(f"10^{28 - scale}" for scale in case.scales)
    config = " ".join(map(number, (*case.targets, *case.rates)))
    return (f"runCase {' '.join(map(str, case.assets))} ⟨{ticks},by decide⟩ {config} "
            f"{case.wallet} {str(case.once).lower()} [{','.join(calls)}]")


class N3xExecution(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.N3xJournal")
        cls.cases = list(scenarios())
        program = PROGRAM + "\n#eval IO.println (Lean.toJson [\n" + ",\n".join(
            to_lean(case) for case in cls.cases) + "\n]).compress\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=program, capture_output=True)
        if result.returncode:
            raise AssertionError(result.stdout + result.stderr)
        cls.traces, cls.journals = {}, {}
        for case, (trace, journal) in zip(cls.cases, json.loads(result.stdout), strict=True):
            cls.traces[case.name] = trace
            cls.journals[case.name] = journal

    def test_quotes_plans_receipts_and_state_after_every_attempt(self):
        for case in self.cases:
            with self.subTest(case=case.name):
                actual = self.traces[case.name]
                expected = reference(case)
                self.assertEqual(len(actual), len(expected))
                for i, (row, want) in enumerate(zip(actual, expected, strict=True)):
                    with self.subTest(step=i, call=case.calls[i-1] if i else "configure"):
                        self.assertEqual(row, want)

    def test_zero_payout_is_quotable_but_cannot_burn(self):
        _, _, deposit_row, small, full, replay = self.traces["zero payout"]
        self.assertEqual(small[:3], [[0, 0], [0, 0, 0, 0], []])
        self.assertEqual(small[3], deposit_row[3])
        self.assertEqual(full[:3], [[1, 1], [4*UNIT, 2*UNIT, UNIT, UNIT], [4*UNIT]])
        self.assertEqual(full[3][:13], [0]*13)
        self.assertEqual(replay[3], full[3])

    def test_journal_names_postings_claim_totals_and_replay(self):
        names = {"deposit": "deposit_and_mint", "burn": "burn_and_redeem",
                 "claimFees": "claim_fees", "tolerance": "set_target_tolerance_bps"}
        for case in self.cases:
            with self.subTest(case=case.name):
                journal = self.journals[case.name]
                trace = reference(case)
                if not trace:
                    self.assertIsNone(journal)
                    continue
                proposed, posted, paid = [], [], 0
                for call, row in zip(case.calls, trace[1:], strict=True):
                    name = "n3x.n3x_hub." + names[call.method]
                    split = row.index([], 4)
                    proposed.append([name, row[4:split]])
                    posted.extend([name, op] for op in row[split+1:])
                    if call.method == "claimFees" and row[2]:
                        paid += row[2][0]
                self.assertEqual(journal["proposed"], proposed)
                self.assertEqual(journal["posted"], posted)
                self.assertEqual(journal["logged"], posted)
                self.assertEqual(journal["paid"], paid)
                self.assertEqual(journal["disbursed"], paid)
                self.assertEqual(journal["snapshot"], trace[-1][3])
                # The first 13 fields belong to the hub book, outside ledger replay.
                self.assertEqual(journal["replay"], trace[-1][3][13:])

        journal = self.journals["repeated fee transfers"]
        self.assertEqual(journal["proposed"][3][1], [
            [1, TRANSFER, VAULT, ALICE, 13*UNIT], [1, TRANSFER, VAULT, ALICE, 13*UNIT],
            [3, TRANSFER, VAULT, ALICE, 27*UNIT]])
        fees = [op for name, op in journal["posted"] if name.endswith(".claim_fees")]
        self.assertEqual(fees, [
            [1, TRANSFER, VAULT, BOB, 13*UNIT], [1, TRANSFER, VAULT, BOB, 13*UNIT],
            [3, TRANSFER, VAULT, BOB, 27*UNIT],
            [1, TRANSFER, VAULT, OWNER, 3*UNIT], [1, TRANSFER, VAULT, OWNER, 3*UNIT],
            [3, TRANSFER, VAULT, OWNER, 7*UNIT]])
        self.assertEqual(journal["paid"], 66*UNIT)

    def test_late_denials_leave_neither_payments_nor_partial_book_updates(self):
        for name, expected in (
            ("admission", ["deposit", "deposit", "burn"]),
            ("fees", ["claimFees"]),
            ("repeated legs", ["deposit"]),
            ("single issuance", ["deposit", "deposit"]),
        ):
            rows = self.traces[name]
            case = next(c for c in self.cases if c.name == name)
            previous = rows[0][1]
            denied = []
            for call, row in zip(case.calls, rows[1:], strict=True):
                # All deposit denials happen after at least two legs. The
                # burn and claim cases here reject the last payout (coin 3).
                if row[0] == [1, 0] and (call.method == "deposit" or call.deny == 3):
                    self.assertEqual(row[3], previous)
                    split = row.index([], 4)
                    self.assertEqual(len(row[4:split]), 3 if call.method == "claimFees" else 4)
                    self.assertEqual(row[split+1:], [])
                    denied.append(call.method)
                previous = row[3]
            with self.subTest(case=name):
                self.assertEqual(denied, expected)


if __name__ == "__main__":
    unittest.main()
