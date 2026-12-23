"""Synthetic escrow and intent histories with independent integer ledger checks."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_escrow_execution as proof
from lean_test_support import build_lean_modules

U = 10**28


class Call(NamedTuple):
    kind: str
    actor: int
    now: int
    args: tuple = ()
    key: int = 0
    role: bool = True
    event: tuple = (None, None)
    denied_destination: int = 5


class Row(NamedTuple):
    owner: int
    asset: int
    amount: int
    expiry: int
    opened: int
    terms: tuple
    status: int = 1
    receipt: tuple = ()


def reference(venue, fee_account, unit7, unit8, calls, *, journal=False):
    units = {7: unit7, 8: unit8}
    cash = {7: [3 * U, 4 * U, 25 * U, 31 * U, 40 * U], 8: [5 * U, 6 * U, 18 * U, 23 * U, 32 * U]}
    book = {}

    def apply(event, funds, staged):
        op, who, now, args, key, role, payload, denied = event

        def pay(asset, src, dst, q):
            if q == 0:
                return True
            if src == dst or dst == denied or q % units[asset] or not 0 < q <= funds[asset][src]:
                return False
            funds[asset][src] -= q
            funds[asset][dst] += q
            staged.append([asset, src, dst, q])
            return True

        escrow = venue == "escrow"
        if not role or (not escrow and not fee_account):
            return False
        if op in ("openEscrow", "openIntent"):
            if key in book:
                return False
            if op == "openEscrow":
                taker, asset, q, expiry, code = args
                if not escrow or code <= 0 or (expiry and expiry < now):
                    return False
                terms = taker, code
            else:
                asset, output, q, minimum, bps, expiry, nonce = args
                if (escrow or asset == output or not minimum or not 0 <= bps <= 10000
                        or now > expiry or nonce < 0 or q % units[asset]):
                    return False
                terms = output, minimum, bps, nonce
            if not q or not pay(asset, who, 0, q):
                return False
            book[key] = Row(who, asset, q, expiry, now, terms)
            return True
        if key not in book or book[key].status != 1:
            return False
        r = book[key]
        owner, asset, q, expiry = r[:4]
        receipt = (who, now)
        if op in ("accept", "trigger"):
            if not escrow or expiry and now > expiry:
                return False
            taker, code = r.terms
            if op == "trigger":
                if payload != (key, code):
                    return False
            elif who != taker or args[0] != code:
                return False
            if not pay(asset, 0, taker, q):
                return False
            receipt += (code, int(op == "trigger"))
            status = 2
        elif op in ("cancel", "refund"):
            if op == "cancel":
                if who != owner:
                    return False
                status = 3
            else:
                if not escrow or not 0 < expiry < now:
                    return False
                status = 4
            if not pay(asset, 0, owner, q):
                return False
        else:
            assert op == "fill"
            if escrow or now > expiry or who == 0:
                return False
            output, minimum, bps, _ = r.terms
            delivered = args[0]
            if delivered < minimum or delivered % units[output]:
                return False
            fee = int(Fraction(q // units[asset]) * Fraction(bps, 10000)) * units[asset]
            if who != owner and not pay(output, who, owner, delivered):
                return False
            if not pay(asset, 0, who, q - fee) or not pay(asset, 0, fee_account, fee):
                return False
            receipt += (delivered, fee)
            status = 2
        book[key] = r._replace(status=status, receipt=receipt)
        return True

    for call in calls:
        funds = {a: xs.copy() for a, xs in cash.items()}
        staged = []
        passed = apply(call, funds, staged)
        if passed:
            cash = funds
        if journal:
            # Capture actual transfer order before any receipt is built.
            # An error on a later leg rolls back all earlier postings.
            yield staged if passed else []
            continue
        summary = [int(passed)]
        if passed:
            summary.extend(book[call.key].receipt)
        for a, xs in cash.items():
            reserved = sum(r.amount for r in book.values() if r.asset == a and r.status == 1)
            summary.extend([sum(xs), *xs, reserved])
        for key in range(3):
            if key not in book:
                summary.append(0)
            else:
                r = book[key]
                summary.extend([r.status, *r[:5], *r.terms, *r.receipt])
        yield summary


def examples():
    start = Call("openEscrow", 2, 5, (3, 7, 8 * U, 9, 12))
    accept = Call("accept", 3, 9, (12,))
    trigger = Call("trigger", 4, 9, event=(0, 12))
    cancel = Call("cancel", 2, 10)
    refund = Call("refund", 4, 10)

    def escrow(*calls):
        return "escrow", 0, U, 1, calls

    yield escrow(accept, trigger, cancel, refund,
                 *(start._replace(args=args) for args in (
                     (3, 7, 0, 9, 12), (3, 7, U, -1, 12), (3, 7, U, 4, 12),
                     (3, 7, U, 9, -1), (3, 7, U, 9, 0), (3, 7, U + 1, 9, 12),
                     (3, 7, 26 * U, 9, 12))),
                 start._replace(role=False), start._replace(actor=0), start._replace(denied_destination=0),
                 start, start._replace(actor=1), accept._replace(actor=2), accept._replace(args=(11,)),
                 accept._replace(role=False), accept._replace(denied_destination=3),
                 refund._replace(now=9), accept, accept, trigger, refund, cancel, start._replace(now=10))
    yield escrow(start, *(trigger._replace(event=payload) for payload in (
        (0, None), (None, 12), (None, None), (1, 12), (0, 13), (0, -1))),
        trigger._replace(role=False), trigger._replace(denied_destination=3), trigger, trigger)
    yield escrow(start, accept._replace(now=10), trigger._replace(now=10), cancel._replace(actor=3),
                 refund._replace(role=False), refund._replace(denied_destination=2), refund, cancel, refund)
    yield escrow(start, cancel._replace(role=False), cancel._replace(denied_destination=2), cancel, refund)
    yield escrow(start._replace(args=(0, 7, U, 0, 1)), trigger._replace(event=(0, 1)),
                 accept._replace(actor=0, args=(1,)), refund, cancel)
    yield escrow(start, start._replace(key=1, args=(2, 7, U, 5, 1)),
                 start._replace(key=2, args=(3, 8, 1, 0, 1)),
                 trigger._replace(key=1, event=(1, 1), now=5), accept, refund._replace(key=2),
                 trigger._replace(key=2, event=(2, 1), now=999))

    order = Call("openIntent", 2, 5, (7, 8, 11 * U, 2 * U, 3333, 9, 40))
    fill = Call("fill", 3, 9, (2 * U,))

    def router(*calls):
        return "router", 1, U, 10**26, calls

    yield router(fill, cancel, start, order._replace(role=False),
                 *(order._replace(args=order.args[:i] + (x,) + order.args[i+1:])
                   for i, x in ((0, 8), (2, 0), (2, U + 1), (2, 26 * U), (3, 0), (4, -1),
                                (4, 10001), (5, -1), (5, 4), (6, -1))),
                 order._replace(actor=0), order._replace(denied_destination=0), order, order,
                 fill._replace(args=(U,)), fill._replace(args=(2 * U + 1,)), fill._replace(args=(24 * U,)),
                 fill._replace(role=False), fill._replace(actor=0),
                 *(fill._replace(denied_destination=d) for d in (2, 3, 1)), fill, fill, cancel,
                 order._replace(now=10, args=(*order.args[:5], 11, 41)))
    yield router(order, fill._replace(now=10), cancel._replace(actor=3), cancel._replace(role=False),
                 cancel._replace(denied_destination=2), refund, cancel, fill._replace(now=11))
    yield router(order, order._replace(key=1, actor=1, args=(8, 7, 3 * U, U, 2500, 10, 40)),
                 order._replace(key=2), accept, trigger, fill._replace(key=1),
                 fill._replace(key=2, actor=2, args=(1000 * U,)), cancel)
    yield "router", 0, U, U, [order]
    yield escrow(order, start, fill)
    # Full fees suppress the net leg, zero fees suppress the last leg. Even
    # with a zero net amount, custody cannot be a solver. Test both aliases.
    for unit in (1, 10**21, U):
        for bps in (0, 1, 3333, 9999, 10000):
            opened = order._replace(args=(7, 8, 11 * U + unit, U + 1, bps, 5, 0))
            now = fill._replace(now=5)
            for solver in (1, 2, 3):
                yield "router", 1, unit, U, [
                    opened, now._replace(actor=0), now._replace(actor=solver, args=(U + 1,)),
                    now._replace(actor=solver, denied_destination=1),
                    now._replace(actor=solver), now, cancel,
                ]
    for bps, blocked in ((0, 1), (10000, 3)):
        yield router(order._replace(args=(*order.args[:4], bps, 9, 0)),
                     fill._replace(denied_destination=blocked), fill)
    yield "router", 2, U, U, [order, fill]


PROGRAM = """
import SoraSwap.EscrowExit
import SoraSwap.EscrowJournal
open SoraSwap SoraSwap.Escrow SoraSwap.EscrowExecution SoraSwap.EscrowExecution.Projection

example :
    let route := EscrowJournal.name (n := 5)
    [route .escrow (.openEscrow 1 7 5 9 3), route .escrow (.accept 3),
     route .escrow .trigger, route .escrow .cancel, route .escrow .refund,
     route .router (.openIntent 7 8 5 2 0 9 4), route .router .cancel,
     route .router (.fill 2)] =
    ["escrow.conditional_escrow.open_escrow", "escrow.conditional_escrow.accept_escrow",
     "escrow.conditional_escrow.native_by_call_settle", "escrow.conditional_escrow.cancel_escrow",
     "escrow.conditional_escrow.refund_expired", "intents.settlement_router.open_intent",
     "intents.settlement_router.cancel_intent", "intents.settlement_router.fill_intent"] := rfl

structure Attempt where
  actor : Fin 5
  slot : Nat
  allowed : Bool
  key : Nat
  eventId : Option Nat
  eventCode : Option Int
  denied : Nat
  action : Call 5

def receiptFields : Option (Receipt 5) → List Nat
  | none => []
  | some r => [r.caller.val, r.slot] ++ match r.outcome with
    | .accepted code triggered => [code, triggered.toNat]
    | .filled output fee => [output, fee]
    | _ => []

def fields (_ : Escrow.Config 5) (s : State 5) (_ : Nat) (attempt : Option (Result 5)) : List Nat :=
  let entry := fun i => match s.book i with
    | some x =>
      let a := x.terms
      let kind := match a.kind with
        | .escrow taker code => [taker.val, code]
        | .intent output minimum bps nonce => [output, minimum, bps, nonce]
      [status x.result, a.owner.val, a.asset, a.amount, a.expiry, x.opened] ++ kind ++ receiptFields x.result
    | none => [0]
  let coin := fun a =>
    let b := s.ledger.balance a
    [s.ledger.supply a, b 0, b 1, b 2, b 3, b 4, reserved s a [0,1,2]]
  [attempt.isSome.toNat] ++ receiptFields (attempt.bind Result.receipt) ++ coin 7 ++ coin 8 ++
    entry 0 ++ entry 1 ++ entry 2

def postings (c : Escrow.Config 5) (_ : State 5) (key : Nat) (attempt : Option (Result 5)) :
    List (List Nat) :=
  match attempt with
  | none => []
  | some out => (EscrowJournal.record c out.state key).map fun op =>
    match op.action with
    | .transfer src dst q => [op.asset, src.val, dst.val, q]
    | _ => []  -- any unexpected action produces a mismatching row

def runTrace {α : Type} (observe : Escrow.Config 5 → State 5 → Nat → Option (Result 5) → α)
    (v : Venue) (fees : Fin 5) (u w : Nat) (calls : List Attempt) : List α :=
  let tick := fun a => max 1 (if a == 7 then u else w)
  let c : Escrow.Config 5 := ⟨0, fees, tick, fun _ => Nat.le_max_left _ _⟩
  let l : Ledger.State 5 := ⟨fun _ => .closed,
    fun a => (if a == 7 then 103 else if a == 8 then 84 else 0) * 10^28,
    fun a i => (if a == 7 then [3,4,25,31,40][i.val]?.getD 0
       else if a == 8 then [5,6,18,23,32][i.val]?.getD 0 else 0) * 10^28⟩
  let go := fun (acc : State 5 × List α) (e : Attempt) =>
    let auth := fun (_ : Ledger.State 5) (op : Ledger.Op 5) => match op.action with
      | .transfer _ dst q => dst.val != e.denied && q % tick op.asset == 0
      | _ => false
    let ctx : Context 5 := ⟨e.actor, e.slot, e.allowed, e.eventId, e.eventCode, auth⟩
    let attempt := execute v c ctx acc.1 e.key e.action
    let next := applyCall v c ctx acc.1 e.key e.action
    (next, observe c next e.key attempt :: acc.2)
  (calls.foldl go (initial l, [])).2.reverse
"""


def lean_trace(venue, fees, u, w, calls, *, journal=False):
    def optional(x):
        return "none" if x is None else f"some ({x})"

    def encode(e):
        event = ",".join(map(optional, e.event))
        call = " ".join([f".{e.kind}", *(f"({x})" for x in e.args)])
        return f"⟨{e.actor},{e.now},{str(e.role).lower()},{e.key},{event},{e.denied_destination},{call}⟩"

    observer = "postings" if journal else "fields"
    return f"runTrace {observer} .{venue} {fees} {u} {w} [\n" + ",\n".join(map(encode, calls)) + "]"


class EscrowExecution(unittest.TestCase):
    def checked_traces(self, cases, *, journal=False):
        build_lean_modules("SoraSwap.EscrowExit", "SoraSwap.EscrowJournal")
        code = PROGRAM + "#eval [\n" + ",\n".join(lean_trace(*s, journal=journal) for s in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=code, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        traces = json.loads(result.stdout)
        for i, (case, states) in enumerate(zip(cases, traces, strict=True)):
            for call, actual, expected in zip(case[-1], states, reference(*case, journal=journal), strict=True):
                with self.subTest(trace=i, call=call):
                    self.assertEqual(actual, expected)
        return traces

    def test_traces(self):
        self.checked_traces(list(examples()))

    def test_committed_postings(self):
        trigger = Call("trigger", 1, 9, event=(0, 12))
        refund = Call("refund", 3, 9, key=1)
        escrow = ("escrow", 0, U, U, [
            Call("openEscrow", 2, 5, (3, 7, 4 * U, 9, 12)),
            Call("openEscrow", 4, 6, (1, 8, 7 * U, 8, 14), key=1),
            trigger, trigger, refund._replace(denied_destination=4), refund, refund,
        ])
        fill = Call("fill", 3, 9, (3 * U,))
        router = ("router", 1, U, U, [
            Call("openIntent", 2, 5, (7, 8, 10 * U, 2 * U, 2500, 9, 42)),
            Call("openIntent", 4, 5, (7, 8, 6 * U, U, 10000, 9, 43), key=1),
            Call("openIntent", 3, 6, (7, 8, 5 * U, U, 0, 9, 44), key=2),
            fill._replace(denied_destination=1), fill, fill,
            fill._replace(actor=4, key=1, denied_destination=4),
            fill._replace(actor=2, key=2, denied_destination=1),
        ])
        alias = ("router", 1, U, U, [
            Call("openIntent", 2, 5, (7, 8, 10 * U, U, 5000, 9, 45)),
            fill._replace(actor=1),
        ])
        # Compare every batch with the independent transfer trace. Include the
        # existing matrix of failed openings, cancellation, fees and precision.
        locked, solved, shared, *_ = self.checked_traces([escrow, router, alias, *examples()], journal=True)
        self.assertEqual(locked[2:], [[[7, 0, 3, 4 * U]], [], [], [[8, 0, 4, 7 * U]], []])
        self.assertEqual(solved[3:], [
            [],  # fee refused after two locally successful transfers
            [[8, 3, 2, 3 * U], [7, 0, 3, 8 * U], [7, 0, 1, 2 * U]],
            [],  # replay cannot republish the stored receipt
            [[7, 0, 1, 6 * U]],  # owner solves, full fee
            [[8, 2, 3, 3 * U], [7, 0, 2, 5 * U]],  # zero fee
        ])
        # Solver and fee recipient coincide. Equal postings remain separate.
        self.assertEqual(shared[1], [[8, 1, 2, 3 * U], [7, 0, 1, 5 * U], [7, 0, 1, 5 * U]])

    def test_owner_and_expiry_refund_race(self):
        # Both exits are admitted at slot 10. Their grants differ, and
        # the keeper cannot collect a transfer to its own account.
        cancel = Call("cancel", 2, 10, denied_destination=3)
        refund = Call("refund", 4, 10, denied_destination=4)
        prefix = [
            Call("openEscrow", 2, 5, (3, 7, 8 * U, 9, 12)),
            Call("openEscrow", 3, 6, (4, 7, 11 * U, 0, 34), key=1),
            refund._replace(now=9),
            Call("trigger", 4, 10, event=(0, 12)),
            cancel._replace(denied_destination=2),
            refund._replace(denied_destination=2),
        ]
        suffix = [Call("cancel", 3, 11, key=1), refund._replace(now=12), cancel._replace(now=12)]
        cases = [("escrow", 0, U, 1, prefix + order + suffix)
                 for order in ([cancel, refund], [refund, cancel])]
        left, right = self.checked_traces(cases)
        self.assertEqual(left[:len(prefix)], right[:len(prefix)])
        for trace, actor, status in ((left, 2, 3), (right, 4, 4)):
            self.assertEqual([step[0] for step in trace], [1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0])
            winner, loser = trace[len(prefix):len(prefix) + 2]
            self.assertEqual(winner[:3], [1, actor, 10])
            self.assertEqual(winner[3:], loser[1:])  # losing attempt changes no stored field
            # A failed attempt has no new receipt. Its next 14 numbers
            # are supply, five balances and the reserved total for each asset.
            self.assertEqual(loser[1:8], [q * U for q in (103, 14, 4, 25, 20, 40, 11)])
            self.assertEqual(loser[15:25], [status, 2, 7, 8 * U, 9, 5, 3, 12, actor, 10])
            self.assertEqual(trace[-1][1:8], [q * U for q in (103, 3, 4, 25, 31, 40, 0)])
        for i in (len(prefix) + 1, -1):
            self.assertEqual(left[i][1:15], right[i][1:15])
            self.assertEqual(left[i][25:], right[i][25:])

    def check_changes(self, venue, changes):
        escrow, router, model = proof.ESCROW.read_text(), proof.ROUTER.read_text(), proof.MODEL.read_text()
        source = escrow if venue == "escrow" else router
        proof.check(escrow, router, model)
        for name, edits in changes.items():
            marker = name if name in {"hajimari", "seiyaku"} else "fn " + name + "("
            start, found, tail = source.partition(marker)
            self.assertTrue(found)
            if start.rstrip().endswith("kotoage"):
                edits.append(("authorize(AssetOps)", "authorize(anyone)"))
            for old, new in edits:
                with self.subTest(venue=venue, function=name, fragment=old):
                    self.assertIn(old, tail.partition("fn ")[0])
                    mutated = start + found + tail.replace(old, new, 1)
                    pair = (mutated, router) if venue == "escrow" else (escrow, mutated)
                    with self.assertRaises(ValueError):
                        proof.check(*pair, model)

    def test_conditional_drift(self):
        self.check_changes("escrow", {
            "seiyaku": [("int> EscrowStatus", "quantity> EscrowStatus")],
            "assert_escrow_exists": [("EscrowMaker.contains", "EscrowTaker.contains")],
            "assert_complete_escrow": [("EscrowConditionCode.contains", "EscrowAmount.contains")],
            "move_asset_if_needed": [
                ("amount > 0", "amount >= 0"), ("source != destination", "source == destination"),
                ("source: source", "source: destination"), ("destination: destination", "destination: source"),
                ("asset_definition: asset", "asset_definition: coin"), ("amount: amount", "amount: 0"),
            ],
            "accept_impl": [
                ("assert_complete_escrow", "assert_escrow_exists"), ("== 1,", "!= 1,"),
                ("== condition_code,", "!= condition_code,"), ("expiry_slot > 0", "expiry_slot >= 0"),
                ("current_slot <=", "current_slot <"), ("!triggered", "triggered"),
                ("taker == context::authority()", "taker != context::authority()"),
                ("EscrowStatus[escrow_id] = 2", "EscrowStatus[escrow_id] = 1"),
                ("= current_slot;", "= expiry_slot;"), ("source: EscrowContractId", "source: taker"),
                ("destination: taker", "destination: context::authority()"), ("amount: amount", "amount: 0"),
                ("return amount", "return 0"),
            ],
            "hajimari": [
                ("= escrow_account;", "= context::authority();"), ("account: context::authority()", "account: escrow_account"),
                ("CanExecuteTrigger", "CanModifyTriggerMetadata"), ("soraswap_escrow_settle", "other"),
                ("-> native_by_call_settle", "-> accept_escrow"), ("repeats indefinitely", "repeats 1"),
            ],
            "open_escrow": [
                ("+ (who == EscrowContractId", "+ (who == taker"),
                ("!EscrowMaker.contains", "EscrowMaker.contains"), ("amount > 0", "amount >= 0"),
                ("expiry_slot >= context::block_height(),", "expiry_slot > context::block_height(),"),
                ("condition_code > 0", "condition_code >= 0"), ("source: context::authority()", "source: taker"),
                ("destination: EscrowContractId", "destination: taker"), ("amount: amount", "amount: 0"),
                ("= context::authority();", "= taker;"), ("= taker;", "= context::authority();"),
                ("= amount;", "= 0;"), ("= expiry_slot;", "= 0;"), ("= condition_code;", "= expiry_slot;"),
                ("= 1;", "= 2;"),
            ],
            "accept_escrow": [("triggered: false", "triggered: true")],
            "native_by_call_settle": [
                ("get_name", "get_int"), ('"escrow_id"', '"intent_id"'), ('"condition_code"', '"condition"'),
                ("triggered: true", "triggered: false"), ("condition_code: condition_code", "condition_code: 1"),
                ("require(false", "require(true"),
            ],
            "cancel_escrow": [
                ("+ (who == maker", "- (who == maker"),
                ("EscrowRefundedSlot.get", "EscrowAcceptedSlot.get"),
                ("maker == context::authority()", "maker != context::authority()"), ("== 1,", "== 2,"),
                ("= 3;", "= 1;"), ("destination: maker", "destination: taker"),
            ],
            "refund_expired": [
                ("old(EscrowMaker.get", "old(EscrowTaker.get"),
                ("who == maker && coin == asset ? result", "who == maker && coin == asset ? 0"),
                ("== 1,", "!= 1,"), ("expiry_slot > 0", "expiry_slot >= 0"),
                ("current_slot > expiry_slot", "current_slot >= expiry_slot"), ("= 4;", "= 1;"),
                ("source: EscrowContractId", "source: maker"), ("destination: maker", "destination: context::authority()"),
                ("amount: amount", "amount: 0"),
            ],
        })

    def test_router_drift(self):
        self.check_changes("router", {
            "seiyaku": [("AccountId RouterFeeAccount", "Name RouterFeeAccount")],
            "checked_asset_scale": [
                ("unwrap_or(28)", "unwrap_or(0)"), ("divisor: 1", "divisor: 2"),
                ("Rounding::floor", "Rounding::ceil"), ("== amount", "!= amount"),
            ],
            "solver_fee": [
                ("value: bps", "value: scale"), ("10_000", "100"), ("scale: scale", "scale: 28"),
                ("Rounding::floor", "Rounding::ceil"),
            ],
            "move_asset": [
                ("amount > 0", "amount >= 0"), ("source != destination", "source == destination"),
                ("source: source", "source: destination"), ("destination: destination", "destination: source"),
                ("asset_definition: asset", "asset_definition: coin"), ("amount: amount", "amount: 0"),
            ],
            "assert_intent_exists": [("IntentOwner.contains", "IntentSolver.contains")],
            "assert_intent_complete": [("IntentSolverFeeBps.contains", "IntentOwner.contains")],
            "intent_owner": [("IntentOwner.get", "IntentSolver.get")],
            "assert_intent_owner": [("== context::authority()", "!= context::authority()")],
            "hajimari": [("custody_account !=", "custody_account =="), ("= fee_account;", "= custody_account;")],
            "open_intent": [
                ("!IntentOwner.contains", "IntentOwner.contains"), ("input_asset !=", "input_asset =="),
                ("amount_in > 0", "amount_in >= 0"), ("min_out > 0", "min_out >= 0"),
                ("solver_fee_bps >= 0", "solver_fee_bps > 0"), ("solver_fee_bps <=", "solver_fee_bps <"),
                ("deadline_slot >=", "deadline_slot >"), ("nonce >= 0", "nonce > 0"),
                ("checked_asset_scale(input_asset, amount_in);", ""),
                ("source: context::authority()", "source: RouterFeeAccount"),
                ("destination: RouterCustodyAccount", "destination: RouterFeeAccount"),
                ("asset: input_asset", "asset: output_asset"), ("amount: amount_in", "amount: min_out"),
                ("= context::authority();", "= RouterFeeAccount;"), ("= output_asset;", "= input_asset;"),
                ("= amount_in;", "= min_out;"), ("= min_out;", "= amount_in;"), ("= solver_fee_bps;", "= 0;"),
                ("= deadline_slot;", "= nonce;"), ("= nonce;", "= 0;"), ("= 1;", "= 2;"),
            ],
            "cancel_intent": [
                ("assert_intent_owner", "assert_intent_exists"), ("== 1,", "!= 1,"),
                ("destination: context::authority()", "destination: RouterFeeAccount"), ("= 3;", "= 1;"),
            ],
            "fill_intent": [
                ("assert_intent_complete", "assert_intent_exists"), ("== 1,", "== 2,"),
                ("amount_out >=", "amount_out >"), ("fill_slot <=", "fill_slot <"),
                ("solver != RouterCustodyAccount", "solver == RouterCustodyAccount"),
                ("checked_asset_scale(input_asset, amount_in)", "28"), ("amount_in - fee", "amount_in + fee"),
                ("checked_asset_scale(output_asset, amount_out);", ""), ("solver != owner", "solver == owner"),
                ("source: solver", "source: owner"), ("destination: owner", "destination: solver"),
                ("asset: output_asset", "asset: input_asset"), ("amount: amount_out", "amount: amount_in"),
                ("source: RouterCustodyAccount", "source: solver"), ("destination: solver", "destination: owner"),
                ("asset: input_asset", "asset: output_asset"), ("amount: solver_input", "amount: amount_in"),
                ("destination: RouterFeeAccount", "destination: owner"), ("amount: fee", "amount: solver_input"),
                ("= 2;", "= 1;"), ("= solver;", "= owner;"), ("= amount_out;", "= amount_in;"),
                ("= fee;", "= amount_in;"), ("= fill_slot;", "= 0;"),
            ],
        })

    def test_projection_drift(self):
        escrow, router, model = proof.ESCROW.read_text(), proof.ROUTER.read_text(), proof.MODEL.read_text()
        changed = escrow.replace("current_slot <= expiry_slot", "current_slot < expiry_slot")
        self.assertIn("ctx.slot < r.terms.expiry", proof.project(changed, router))
        changed = router.replace("amount_in - fee", "amount_in + fee")
        self.assertIn("(o.amount + cost)", proof.project(escrow, changed))
        for old, new in (
            ("none => 1", "none => 2"), ("=> 2", "=> 1"), ("=> 3", "=> 4"), ("=> 4", "=> 3"),
            ("q > 0", "q ≥ 0"), ("src ≠ dst", "src = dst"), ("transfer src dst q", "transfer dst src q"),
            ("* c.tick asset = q", "* c.tick asset ≠ q"), ("(s.book id).isNone", "(s.book id).isSome"),
            ("ctx.actor c.custody o.amount", "ctx.actor c.fees o.amount"), ("ctx.slot, none", "0, none"),
            ("result := receipt", "result := none"), ("(stored : Int) = code", "(stored : Int) ≠ code"),
            ("ctx.slot ≤ r.terms.expiry", "ctx.slot < r.terms.expiry"), ("triggered ∨ taker", "true ∨ taker"),
            ("c.custody taker", "c.custody ctx.actor"), ("code false", "code true"),
            ("ctx.eventId = some id", "ctx.eventId = some 0"), ("r.terms.owner = ctx.actor", "true"),
            ("r.terms.expiry > 0", "r.terms.expiry ≥ 0"), ("ctx.slot > r.terms.expiry", "ctx.slot ≥ r.terms.expiry"),
            ("c.custody r.terms.owner", "c.custody ctx.actor"), ("q ≥ minimum", "q > minimum"),
            ("ctx.slot ≤ o.expiry", "ctx.slot < o.expiry"), ("ctx.actor ≠ c.custody", "true"),
            ("precise c output q", "true"), ("c.tick o.asset * 10000", "c.tick output * 10000"),
            ("ctx.actor ≠ o.owner", "ctx.actor = o.owner"), ("ctx.actor o.owner delivery", "o.owner ctx.actor delivery"),
            ("o.amount - cost", "o.amount + cost"), ("c.custody c.fees cost", "c.custody ctx.actor cost"),
            ("(.filled q cost)", "(.filled q 0)"), ("expiry ≥ ctx.slot", "expiry > ctx.slot"),
            ("code > 0", "code ≥ 0"), ("input ≠ output", "input = output"), ("minimum > 0", "minimum ≥ 0"),
            ("bps ≤ 10000", "bps < 10000"), ("deadline ≥ ctx.slot", "deadline > ctx.slot"),
            ("nonce ≥ 0", "nonce > 0"), ("precise c input amount", "true"), ("status r.result = 1", "true"),
            ("ctx.assetOps ∧", "true ∧"), ("c.custody ≠ c.fees", "true"), ("getD s", "getD t"),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(escrow, router, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
