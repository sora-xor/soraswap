"""OperatorRegistry traces with two service names and synthetic balances."""
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_operator_execution as proof
from lean_test_support import build_lean_modules

U = 10**28
HEALTHY = 5000 * U


class Terms(NamedTuple):
    owner: int = 2
    bond: int = 7
    vault: int = 0
    fee: int = 8
    collector: int = 1
    minimum: int = 5 * U


class Call(NamedTuple):
    kind: str
    actor: int
    now: int
    args: tuple = ()
    service: int = 0
    role: bool = True
    deny: bool = False
    protect: bool = False


@dataclass
class Record:
    terms: Terms
    bonded: int = 0
    pending: int = 0
    due: int = 0
    fees: int = 0
    health: int = 2 * HEALTHY
    last: int = 0

    def eligible(self):
        return self.health >= HEALTHY and self.bonded >= self.terms.minimum

    def fields(self):
        return [*self.terms, self.bonded, self.pending, self.due, self.fees, self.bonded + self.pending,
                self.fees, int(self.health >= HEALTHY), int(not self.eligible()), self.last]


def reference(tick, calls):
    cash = {7: [3 * U, 4 * U, 25 * U, 31 * U, 40 * U], 8: [5 * U, 6 * U, 18 * U, 23 * U, 32 * U]}
    delay = 7200
    book = {}

    def owed(coin, wallet):
        principal = sum(x.bonded + x.pending for x in book.values()
                        if (x.terms.bond, x.terms.vault) == (coin, wallet))
        fees = sum(x.fees for x in book.values() if (x.terms.fee, x.terms.collector) == (coin, wallet))
        return principal + fees

    def unit(coin):
        return tick if coin == 7 else 1

    def apply(event):
        nonlocal delay
        op, who, now, args, service, role, deny, protect = event

        def transfer(coin, src, dst, q):
            if (deny or src == dst or q % unit(coin) or not 0 < q <= cash[coin][src]
                    or protect and src == who and q > cash[coin][src] - owed(coin, src)):
                return False
            cash[coin][src] -= q
            cash[coin][dst] += q
            return True

        if not role:
            return False
        if op == "setDelay":
            if not 1 <= args[0] <= 1000000:
                return False
            delay = args[0]
            return True
        if op == "register":
            if service in book or not args[0].minimum:
                return False
            book[service] = Record(args[0])
            return True
        if service not in book:
            return False
        x = book[service]
        a = x.terms
        if op == "accrue":
            if not transfer(a.fee, who, a.collector, args[0]):
                return False
            x.fees += args[0]
            return True
        if who != a.owner:
            return False
        if op == "bond":
            if not transfer(a.bond, who, a.vault, args[0]):
                return False
            x.bonded += args[0]
        elif op == "request":
            q = args[0]
            if not 0 < q <= x.bonded or q % unit(a.bond):
                return False
            x.bonded -= q
            x.pending += q
            x.due = now + delay
        elif op == "withdraw":
            if now < x.due or not transfer(a.bond, a.vault, who, x.pending):
                return False
            x.pending = 0
        elif op == "heartbeat":
            slot, health = args
            if x.bonded < a.minimum or not x.last < slot <= now or not 0 <= health <= 2 * HEALTHY:
                return False
            x.health = health
            x.last = slot
        else:
            assert op == "claim"
            if not x.eligible() or not transfer(a.fee, a.collector, who, x.fees):
                return False
            x.fees = 0
        return True

    for event in calls:
        passed = apply(event)
        summary = [int(passed), delay]
        for coin, funds in cash.items():
            summary.extend([sum(funds), *funds, *(owed(coin, i) for i in range(5))])
        for service in (0, 1):
            summary.extend([1, *book[service].fields()] if service in book else [0])
        yield summary


def examples():
    a = Terms()
    reg = Call("register", 4, 1, (a,))
    bond = Call("bond", 2, 2, (8 * U,))
    fee = Call("accrue", 3, 2, (3 * U,))
    take = Call("claim", 2, 5)
    ask = Call("request", 2, 5, (4 * U,))
    withdraw = Call("withdraw", 2, 7205)
    delay = Call("setDelay", 4, 4, (3,))
    report = Call("heartbeat", 2, 3, (3, HEALTHY))

    # Reconfiguration alone does not affect an existing deadline. Further
    # requests restart the delay on the entire pending amount.
    yield 1, [reg, bond, ask, delay._replace(now=6), withdraw._replace(now=8),
              withdraw._replace(now=7204), withdraw, withdraw]
    yield 1, [reg, bond, fee, ask, delay._replace(now=6), ask._replace(now=7),
              withdraw._replace(now=9), withdraw._replace(now=10, deny=True),
              withdraw._replace(now=10), withdraw, take._replace(now=7205)]
    yield 1, [reg, bond, delay, ask, ask._replace(now=8), withdraw._replace(now=8), withdraw._replace(now=11)]
    yield 1, [reg, fee, take._replace(now=2), bond, take, take, fee._replace(now=6), take._replace(now=6)]
    yield 1, [reg, bond, fee, report._replace(args=(3, HEALTHY - 1)), take,
              bond._replace(now=6), take._replace(now=6), report._replace(now=7, args=(4, HEALTHY)),
              take._replace(now=7, deny=True), take._replace(now=7), take._replace(now=8)]
    yield 1, [reg, bond, fee, report, report, report._replace(args=(2, 0)),
              report._replace(args=(4, HEALTHY)), report._replace(args=(0, HEALTHY)), take]
    yield 1, [reg, bond, fee, ask, take, report._replace(now=6), bond._replace(now=7, args=(U,)),
              take._replace(now=8), withdraw, withdraw]
    yield 1, [bond, fee, ask, withdraw, take._replace(now=7206)]
    yield 1, [reg._replace(args=(a._replace(minimum=0),)), reg, reg._replace(args=(a._replace(owner=3),)), bond]
    for q in (0, 1, 1000000, 1000001):
        yield 1, [reg, bond, delay._replace(args=(q,)), ask, withdraw._replace(now=1000004), withdraw._replace(now=1000005)]
    for health in (-1, 0, HEALTHY - 1, HEALTHY, HEALTHY + 1, 2 * HEALTHY, 2 * HEALTHY + 1):
        yield 1, [reg, bond, fee, report._replace(args=(2, health)), take]
    for q in (0, 1, 5 * U - 1, 5 * U, 25 * U, 25 * U + 1):
        yield 1, [reg, bond._replace(args=(q,)), fee, report, take, ask, withdraw]
    for q in (0, 1, 8 * U, 8 * U + 1, 31 * U, 31 * U + 1):
        yield 1, [reg, bond, fee._replace(args=(q,)), take, ask._replace(args=(q,)), withdraw]

    # The admin is allowed to register another account. Only the registered
    # service can bond, request, withdraw, report and collect. Anyone with
    # AssetOps can accrue fees, including while the service is jailed.
    for i, action in enumerate([reg, bond, fee, report, delay, take, ask, withdraw]):
        base = [reg, bond, fee, report, delay, take, ask, withdraw][:i]
        for mod in ({"role": False}, {"actor": 3}, {"deny": True}):
            yield 1, [*base, action._replace(**mod), action]

    for scale in (0, 1, 6, 18, 27, 28):
        tick = 10 ** (28 - scale)
        yield tick, [reg, bond, ask, ask._replace(now=6, args=(1,)), withdraw, withdraw._replace(now=7206)]
        yield tick, [reg, bond._replace(args=(tick + 1,)), bond, ask._replace(args=(tick,)), withdraw]
        yield tick, [reg._replace(args=(a._replace(fee=7),)), bond, fee._replace(args=(1,)), take]

    # Assets, vaults, service keys, payers and the owner may alias.
    for coin in (7, 8):
        for vault in (0, 1, 2, 3):
            terms = a._replace(fee=coin, collector=vault)
            second = terms._replace(owner=3)
            yield 1, [reg._replace(args=(terms,)), reg._replace(args=(second,), service=1),
                      bond, bond._replace(actor=3, service=1), fee, fee._replace(actor=4, service=1),
                      take, ask, take._replace(actor=3, service=1), ask._replace(actor=3, service=1),
                      withdraw, withdraw._replace(actor=3, service=1)]
    yield 1, [reg._replace(args=(a._replace(vault=2),)), bond]
    # An owner used as fee vault can receive deposits from other payers.
    # Neither another caller nor another registration can make claims work.
    yield 1, [reg._replace(args=(a._replace(collector=2),)), bond, fee, take,
              reg._replace(now=6), fee._replace(now=7), take._replace(actor=3, now=8),
              report._replace(args=(9, HEALTHY), now=9), take._replace(now=10)]
    # Boundary of the backing theorem. A separate fee service takes the
    # bond asset. Test a vault acting as payer with and without FreeFunds.
    for protect in (False, True):
        for q in (3 * U, 3 * U + 1):
            yield 1, [reg, reg._replace(service=1, args=(a._replace(fee=7),)), bond,
                      fee._replace(service=1, actor=0, args=(q,), protect=protect),
                      ask._replace(args=(8 * U,)), withdraw]

PROGRAM = """
import SoraSwap.OperatorExecution
open SoraSwap SoraSwap.OperatorExecution SoraSwap.OperatorExecution.Projection

structure Attempt where
  sender : Fin 5
  now : Nat
  allowed : Role
  deny : Bool
  protect : Bool
  call : Call 5 2

def fields (s : State 5 2) (ok : Bool) : List Nat :=
  let entry := fun (id : Fin 2) => match s.book id with
    | some x =>
      let a := x.terms
      let f := x.funds
      [1, a.owner.val, a.bond, a.bondVault.val, a.fee, a.feeVault.val, a.minimum,
       f.bonded, f.pending, f.due, f.fees, f.bondCash, f.feeCash, f.healthy.toNat, f.jailed.toNat, x.last]
    | none => [0]
  let coin := fun a =>
    let b := s.ledger.balance a
    let d := owed s a
    [s.ledger.supply a, b 0, b 1, b 2, b 3, b 4, d 0, d 1, d 2, d 3, d 4]
  [ok.toNat, delaySlots s.delay] ++ coin 7 ++ coin 8 ++ entry 0 ++ entry 1

def runTrace (unit : Nat) (calls : List Attempt) : List (List Nat) :=
  let tick := fun a => if a == 7 then unit else 1
  let l : Ledger.State 5 := ⟨fun _ => .closed,
    fun a => (if a == 7 then 103 else if a == 8 then 84 else 0) * 10^28,
    fun a i => (if a == 7 then [3,4,25,31,40][i.val]?.getD 0
       else if a == 8 then [5,6,18,23,32][i.val]?.getD 0 else 0) * 10^28⟩
  let go := fun (acc : State 5 2 × List (List Nat)) (e : Attempt) =>
    let auth := fun (w : Ledger.State 5) (op : Ledger.Op 5) => match op.action with
      | .transfer src _ q => !e.deny && q % tick op.asset == 0 &&
          (!e.protect || src != e.sender || decide (q ≤ w.balance op.asset src - owed acc.1 op.asset src))
      | _ => false
    let ctx : Context 5 := ⟨e.sender, e.now, fun r => r == e.allowed, auth⟩
    let attempt := execute tick ctx acc.1 e.call
    let next := (applyCall tick ctx acc.1 e.call).state
    (next, fields next attempt.isSome :: acc.2)
  (calls.foldl go (initial l, [])).2.reverse
"""


def lean_trace(tick, calls):
    def encode(e):
        role = {"register": "admin", "setDelay": "admin", "heartbeat": "entry"}.get(e.kind, "assetOps")
        if not e.role:
            role = "admin" if role == "assetOps" else "assetOps"
        if e.kind == "register":
            call = f".register {e.service} ⟨{','.join(map(str, e.args[0]))}⟩"
        elif e.kind == "setDelay":
            call = f".setDelay {e.args[0]}"
        else:
            task = " ".join([f".{e.kind}", *(f"({x})" for x in e.args)])
            call = f".act {e.service} ({task})"
        return f"⟨{e.actor},{e.now},.{role},{str(e.deny).lower()},{str(e.protect).lower()},{call}⟩"

    return f"runTrace {tick} [\n" + ",\n".join(map(encode, calls)) + "]"


class OperatorExecution(unittest.TestCase):
    def test_contract_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        owner = "assert_operator_service(service: service);"
        changes = {
            "": [("7200;", "7201;"), ("1000000;", "1000001;"),
                 ("quantity> OperatorUnbonding;", "decimal> OperatorUnbonding;")],
            "unbond_delay_key": [('"unbond_delay_slots"', '"unbond_delay"')],
            "unbond_delay_slots": [("DEFAULT_UNBOND_DELAY_SLOTS", "MAX_UNBOND_DELAY_SLOTS")],
            "assert_operator_exists": [("OperatorOwner.contains", "OperatorBondVault.contains")],
            "assert_operator_service": [("owner == context::authority()", "owner != context::authority()")],
            "move_asset": [("source != destination", "source == destination"),
                           ("destination: destination", "destination: source"), ("source: source", "source: destination"),
                           ("asset_definition: asset", "asset_definition: coin"), ("amount: amount", "amount: 0")],
            "register_operator": [
                ("!OperatorOwner.contains", "OperatorOwner.contains"), ("min_bond > 0", "min_bond >= 0"),
                ("= operator_owner;", "= context::authority();"), ("= bond_asset;", "= fee_asset;"),
                ("= bond_vault;", "= fee_vault;"), ("= fee_vault;", "= bond_vault;"),
                ("OperatorHealthBps[service] = 10_000", "OperatorHealthBps[service] = 0"),
                ("OperatorJailed[service] = 1", "OperatorJailed[service] = 0"),
            ],
            "bond": [
                (owner, ""), ("amount > 0, OperatorError", "amount >= 0, OperatorError"),
                ("OperatorBondAsset.contains", "OperatorFeeAsset.contains"),
                ("destination: bond_vault", "destination: context::authority()"),
                ("asset: bond_asset", "asset: fee_asset"), ("+ amount;", "- amount;"),
                ("bonded >=", "bonded >"), (">= 5_000", "> 5_000"),
            ],
            "request_unbond": [
                (owner, ""), ("amount <= bonded", "amount < bonded"),
                ("OperatorBondAsset.get", "OperatorFeeAsset.get"), ("definition.numeric_scale.unwrap_or(28)", "28"),
                ("Rounding::floor", "Rounding::ceil"), ("== amount,", "!= amount,"),
                ("bonded - amount", "bonded + amount"), ("+ amount;", "- amount;"),
                ("+ unbond_delay_slots()", "- unbond_delay_slots()"), ("remaining <", "remaining <="),
            ],
            "withdraw_bond": [
                (owner, ""), ("amount > 0", "amount >= 0"), (">= OperatorUnbondReleaseSlot", "> OperatorUnbondReleaseSlot"),
                ("OperatorUnbonding[service] = 0", "OperatorUnbonding[service] = amount"),
                ("source: OperatorBondVault", "source: OperatorFeeVault"),
                ("destination: context::authority()", "destination: bond_vault"),
                ("asset: OperatorBondAsset", "asset: OperatorFeeAsset"), ("return amount", "return 0"),
            ],
            "set_unbond_delay": [("slots >= 1", "slots >= 0"), ("slots <=", "slots <"),
                                 ("RegistrySetting[unbond_delay_key()] = slots", "RegistrySetting[unbond_delay_key()] = 1")],
            "heartbeat": [
                (owner, ""), (">= OperatorMinBond", "> OperatorMinBond"),
                ("slot > OperatorLastHeartbeatSlot", "slot >= OperatorLastHeartbeatSlot"),
                ("slot <= context::block_height()", "slot < context::block_height()"),
                ("health_bps >= 0", "health_bps > 0"), ("health_bps <= 10_000", "health_bps < 10_000"),
                ("health_bps < 5_000", "health_bps <= 5_000"), ("= slot;", "= context::block_height();"),
            ],
            "accrue_fees": [
                ("assert_operator_exists", "assert_operator_service"), ("amount > 0", "amount >= 0"),
                ("source: context::authority()", "source: fee_vault"), ("asset: fee_asset", "asset: bond_asset"),
                ("destination: fee_vault", "destination: bond_vault"), ("+ amount;", "- amount;"),
            ],
            "claim_fees": [
                (owner, ""), ("default: 1) == 0", "default: 1) == 1"),
                ("amount > 0", "amount >= 0"), ("source: fee_vault", "source: bond_vault"),
                ("destination: context::authority()", "destination: fee_vault"),
                ("asset: fee_asset", "asset: bond_asset"), ("OperatorFeesAccrued[service] = 0", "OperatorFeesAccrued[service] = 1"),
                ("return amount", "return 0"),
            ],
        }
        for role, names in (("Admin", ("register_operator", "set_unbond_delay")), ("Entry", ("heartbeat",)),
                            ("AssetOps", ("bond", "request_unbond", "withdraw_bond", "accrue_fees", "claim_fees"))):
            for name in names:
                changes[name].append((f"authorize({role})", "authorize(anyone)"))
        for name, edits in changes.items():
            start, marker, tail = source.partition("fn " + name + "(" if name else "seiyaku")
            for old, new in edits:
                with self.subTest(function=name, fragment=old):
                    self.assertIn(old, tail.partition("fn ")[0])
                    with self.assertRaises(ValueError):
                        proof.check(start + marker + tail.replace(old, new, 1), model)
        with self.assertRaises(ValueError):
            proof.check(source.replace("view fn main", "kotoage fn main"), model)

    def test_model_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        self.assertIn("delay.getD 1", proof.project(source.replace("7200;", "1;")))
        self.assertIn("ctx.now > f.due", proof.project(source.replace(">= OperatorUnbondReleaseSlot", "> OperatorUnbondReleaseSlot")))
        for old, new in (
            ("j = id", "j ≠ id"), ("=> .admin", "=> .entry"), ("=> .assetOps", "=> .admin"),
            ("x.terms.owner = ctx.actor", "x.terms.owner ≠ ctx.actor"),
            ("bonded ≥ x.terms.minimum", "bonded > x.terms.minimum"), ("bondCash + q", "bondCash - q"),
            ("ctx.actor x.terms.bondVault", "ctx.actor x.terms.feeVault"),
            ("tick x.terms.bond", "tick x.terms.fee"), ("q / unit * unit = q", "q / unit * unit ≠ q"),
            ("f.pending + q", "q"), ("ctx.now + delaySlots delay", "f.due + delaySlots delay"),
            ("remaining < x.terms.minimum", "remaining ≤ x.terms.minimum"), ("ctx.now ≥ f.due", "ctx.now > f.due"),
            ("pending := 0", "pending := 1"), ("x.terms.bondVault ctx.actor", "x.terms.feeVault ctx.actor"),
            ("health ≥ 5000", "health > 5000"), ("slot > x.last", "slot ≥ x.last"), ("slot ≤ ctx.now", "slot < ctx.now"),
            ("last := slot", "last := ctx.now"), ("x.funds.fees + q", "x.funds.fees - q"),
            ("f.jailed = false", "f.jailed = true"), ("x.terms.feeVault ctx.actor", "x.terms.bondVault ctx.actor"),
            ("src ≠ dst", "src = dst"), ("transfer src dst", "transfer dst src"),
            ("(s.book id).isNone", "(s.book id).isSome"), ("slots ≥ 1", "slots ≥ 0"), ("slots ≤ 1000000", "slots < 1000000"),
            ("put s id p.next", "s.book"), ("ctx.granted (role call)", "true"), ("getD ⟨s, silent⟩", "getD ⟨t, silent⟩"),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))

    def test_traces(self):
        build_lean_modules("SoraSwap.OperatorExecution")
        cases = list(examples())
        code = PROGRAM + "#eval [\n" + ",\n".join(lean_trace(*s) for s in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=code, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for i, (case, states) in enumerate(zip(cases, json.loads(result.stdout), strict=True)):
            for call, actual, expected in zip(case[1], states, reference(*case), strict=True):
                with self.subTest(trace=i, call=call):
                    self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
