"""Compare cover traces to a synthetic book with independent accounting."""
from dataclasses import dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_cover_execution as proof
from lean_test_support import build_lean_modules

U = 10**28


class Controls(NamedTuple):
    oracle: int = 4
    stale: int = 3
    withdrawal: bool = False
    safe: bool = False
    backlog: int = 2
    cap: int = 2
    configured: bool = True
    rate: int = 2500
    min_term: int = 2
    max_term: int = 15
    min_duration: int = 2
    min_count: int = 2
    min_payout: int = 1
    width: int = 5000


class Terms(NamedTuple):
    lower: int = 50
    upper: int = 100
    payout: int = 8 * U
    term: int = 5
    duration: int = 2
    required: int = 2
    notional: int = U
    premium: int = 2 * U


class Call(NamedTuple):
    actor: int
    now: int
    kind: str
    args: tuple
    deny: bool = False
    controls: Controls | None = None


@dataclass
class Policy:
    owner: int
    terms: Terms
    opened: int
    status: int = 1
    armed: bool = False
    start: int = 0
    count: int = 0
    last: int = -1
    price: int = 0
    attestation: int = 0
    ready: int = 0

    def fields(self):
        elapsed = self.last - self.start if self.count else 0
        return [self.owner, *self.terms, self.opened, self.status, int(self.armed), self.start, elapsed,
                self.count, self.last, self.price, self.attestation, self.ready,
                self.terms.payout if self.status == 3 else 0]


def reference(tick, defaults, attempts):
    # Recompute the totals from the policies, independent of the four
    # running counters in the contract. Account 0 holds the reserve.
    wallet = [2 * U, 70 * U, 100 * U, 50 * U, 0, 0]
    book = {}

    def live():
        return [p for p in book.values() if p.status in (1, 2)]

    def payouts(policies):
        return sum(p.terms.payout for p in policies)

    def execute(event):
        actor, now, kind, args, deny, controls = event
        k = controls or defaults
        reserved = payouts(live())

        def pay(src, dst, q):
            if deny or src == dst or not 0 < q <= wallet[src] or q % tick:
                return False
            wallet[src] -= q
            wallet[dst] += q
            return True

        if kind == "fund":
            return pay(actor, 0, args[0])
        if kind == "withdraw":
            dst, q = args
            return actor == 1 and q <= wallet[0] - reserved and pay(0, dst, q)
        if kind == "buy":
            a = args[0]
            floor = math.ceil(Fraction(a.payout * k.rate, 10000))
            if (k.withdrawal or k.safe or k.backlog > k.cap or not k.configured or k.stale == 0
                    or not 0 <= a.lower < a.upper or Fraction(a.upper - a.lower, a.upper) < Fraction(k.width, 10000)
                    or a.payout < k.min_payout or a.payout % tick or a.notional == 0
                    or not k.min_term <= a.term <= k.max_term or not k.min_duration <= a.duration <= a.term
                    or not k.min_count <= a.required <= 64 or a.premium < floor or len(live()) == 64
                    or wallet[0] < reserved or a.payout - a.premium > wallet[0] - reserved
                    or not pay(actor, 0, a.premium)):
                return False
            book[len(book) + 1] = Policy(actor, a, now)
            return True

        p = book.get(args[0])
        if not p:
            return False
        a = p.terms
        if kind == "observe":
            price, slot, flags, attestation = args[1]
            if (actor != k.oracle or p.status != 1 or price < 0 or flags or attestation <= 0
                    or not now - k.stale <= slot <= now or slot <= max(p.opened, p.last)):
                return False
            if a.lower <= price <= a.upper:
                p.armed, p.count, p.start = True, 0, 0
            elif p.count and slot <= p.last + k.stale:
                p.count += 1
                if slot - p.start >= a.duration and p.count >= a.required:
                    p.status, p.ready = 2, now
            elif p.armed and slot <= p.opened + a.term:
                p.count, p.start = 1, slot
            else:
                p.count, p.start = 0, 0
            p.last, p.price, p.attestation = slot, price, attestation
            return True
        if kind == "expire":
            if p.status != 1 or now <= p.opened + a.term + k.stale or p.count and now <= p.last + 2 * k.stale:
                return False
            p.status = 4
            return True
        assert kind == "claim"
        permitted = now - p.ready >= 7200 if args[1] else p.owner == actor
        if p.status != 2 or not permitted or not pay(0, p.owner, a.payout):
            return False
        p.status = 3
        return True

    for event in attempts:
        passed = execute(event)
        yield [int(passed), sum(wallet), *wallet, 3, 3, len(book) + 1, len(live()), payouts(live()),
               sum(p.terms.premium for p in book.values()), payouts(p for p in book.values() if p.status == 3),
               *[x for i in (1, 2, len(book)) if i in book for x in book[i].fields()]]


def examples():
    k, a = Controls(), Terms()
    fund = Call(1, 9, "fund", (8 * U,))
    sale = Call(2, 10, "buy", (a,))

    def watch(price, slot, now=None, actor=4, flags=0, att=9):
        return Call(actor, slot if now is None else now, "observe", (1, (price, slot, flags, att)))

    def claim(who=2, slot=17, push=False, deny=False):
        return Call(who, slot, "claim", (1, push), deny)

    def expire(slot):
        return Call(3, slot, "expire", (1,))

    def withdraw(q, who=1, dst=3, deny=False):
        return Call(who, 10, "withdraw", (dst, q), deny)

    opened = [fund, sale]
    armed = opened + [watch(50, 11)]
    started = armed + [watch(49, 13)]
    ready = started + [watch(101, 15, 17)]
    # The push deadline uses block height 17. The reported slot was 15.
    for outcome in [claim(slot=7217), claim(3, 7217, True), claim(0, 7217, True), claim(2, 7217, True)]:
        yield 1, k, ready + [claim(3), claim(3, 7216, True), claim(3, 7217, True, True), outcome,
                             fund._replace(now=8000), sale._replace(now=8001), expire(8002),
                             claim(2, 8002), claim(3, 8002, True)]
    yield 1, k, ready + [claim(deny=True), watch(55, 18), expire(100), claim(slot=101)]
    yield 1, k, opened + [expire(18), expire(19), expire(20), claim(2, 21), claim(3, 8000, True)]
    yield 1, k, started + [expire(19), expire(20)]
    yield 1, k, armed + [watch(101, 15), watch(49, 18, 21), claim(slot=21)]
    # A new oracle and longer freshness window apply immediately. Tighter
    # sale terms and a withdrawal freeze do not change the existing policy.
    changed = k._replace(oracle=3, stale=4, withdrawal=True, rate=9999, min_term=7,
                         min_count=6, min_duration=6, min_payout=10 * U)
    yield 1, k, started + [watch(110, 17), watch(110, 17)._replace(controls=changed),
                           watch(110, 17, actor=3)._replace(controls=changed),
                           claim()._replace(controls=changed)]
    # The old breach contributes neither time nor observations after reset.
    yield 1, k, armed + [watch(110, 12), watch(100, 13), watch(110, 14), watch(110, 15),
                         claim(slot=15), watch(110, 16), claim(slot=16)]
    # A gap starts a new breach only if this new start still falls in term.
    yield 1, k, [fund, sale._replace(args=(a._replace(term=6),)), watch(70, 11), watch(0, 12),
                 watch(110, 16), claim(slot=16), watch(110, 18), claim(slot=18)]
    yield 1, k, opened + [watch(0, 11), watch(101, 13), claim(), expire(19)]
    yield 1, k, opened + [watch(100, 11), watch(101, 13), watch(55, 14), watch(110, 16), claim(), expire(19)]
    yield 1, k, started + [watch(0, 17), watch(0, 19), claim(slot=19), expire(21)]
    yield 1, k, opened + [watch(80, 11, actor=2), watch(0, 10), watch(-1, 11), watch(50, 11, flags=1),
                          watch(50, 11, att=0), watch(55, 12, 11), watch(55, 11, 15), watch(55, 12, 15),
                          watch(120, 12, 15), watch(120, 13, 15), watch(120, 14, 15), watch(120, 15), claim()]
    yield 1, k, [fund, sale._replace(args=(a._replace(required=3),)), *ready[2:], claim(),
                 watch(110, 17), claim()]
    yield 1, k, [fund._replace(deny=True), sale, fund._replace(actor=0), fund._replace(args=(0,)),
                 fund._replace(args=(71 * U,)), fund, sale._replace(deny=True), sale._replace(actor=0),
                 sale, withdraw(0), withdraw(4 * U + 1), withdraw(4 * U, who=2), withdraw(4 * U, dst=0),
                 withdraw(4 * U, deny=True), withdraw(4 * U), *ready[2:], claim()]
    yield 1, k, opened + [sale._replace(actor=3), fund._replace(now=10), sale._replace(actor=3),
                          *ready[2:], claim(), Call(3, 20, "expire", (2,))]
    yield 1, k, [claim(slot=1), expire(2), *opened, Call(3, 20, "expire", (0,)), Call(2, 20, "claim", (2, False))]
    small = sale._replace(args=(a._replace(payout=U, premium=U),))
    yield 1, k, [small] * 65 + [expire(19), small._replace(now=19), expire(20)]
    for name, value in (("withdrawal", True), ("safe", True), ("cap", 1), ("configured", False),
                        ("stale", 0), ("rate", 2501), ("min_payout", 8 * U + 1), ("width", 5001)):
        yield 1, k._replace(**{name: value}), opened
    for name, value in (("lower", -1), ("lower", 51), ("upper", 50), ("term", 1), ("term", 16),
                        ("duration", 1), ("duration", 6), ("required", 1), ("required", 64),
                        ("required", 65), ("notional", 0), ("premium", 2 * U - 1),
                        ("premium", 100 * U + 1), ("payout", 0), ("payout", 8 * U + 1)):
        yield 1, k, [fund, sale._replace(args=(a._replace(**{name: value}),))]
    for scale in (0, 1, 6, 18, 27, 28):
        tick = 10 ** (28 - scale)
        for payout, premium in ((8 * U, 2 * U), (8 * U + 1, 3 * U), (8 * U, 2 * U + 1),
                                (8 * U + tick, 2 * U + tick), (14 * U, 4 * U), (14 * U + tick, 4 * U)):
            terms = a._replace(payout=payout, premium=premium)
            yield tick, k, [fund, sale._replace(args=(terms,)), *ready[2:], claim()]

PROGRAM = """
import SoraSwap.CoverExecution
open SoraSwap SoraSwap.CoverExecution SoraSwap.CoverExecution.Projection

structure Attempt where
  sender : Fin 6
  now : Nat
  deny : Bool
  call : Call 6
  controls : Option (Controls 6)

def fields (s : State 6) (ok : Bool) : List Int :=
  let summary := fun (id : Nat) => match lookup s id with
    | some x =>
      let a := x.terms
      let p := x.track
      [Int.ofNat x.owner.val, a.lower, a.upper, a.payout, a.term, a.duration, a.required,
       a.notional, a.premium, x.opened, x.status, p.armed.toNat, p.start, p.elapsed, p.count,
       p.last, p.price, p.attestation, x.ready, x.paid]
    | none => []
  let l := s.ledger
  let b := l.balance 7
  [Int.ofNat ok.toNat, l.supply 7, b 0, b 1, b 2, b 3, b 4, b 5, l.supply 8, l.balance 8 1,
    nextId s, s.live, s.reserved, s.premiums, s.settled] ++ summary 1 ++ summary 2 ++ summary s.book.length

def runTrace (tick : Nat) (k : Controls 6) (attempts : List Attempt) : List (List Int) :=
  let c : Config 6 := ⟨1,0,7,tick⟩
  let l : Ledger.State 6 := ⟨fun _ => .closed,
    fun a => if a == 7 then 222 * 10^28 else if a == 8 then 3 else 0,
    fun a i => if a == 7 then
      (if i == 0 then 2 else if i == 1 then 70 else if i == 2 then 100 else if i == 3 then 50 else 0) * 10^28
      else if a == 8 && i == 1 then 3 else 0⟩
  let go := fun (acc : State 6 × List (List Int)) (e : Attempt) =>
    let k := e.controls.getD k
    let auth := fun (_ : Ledger.State 6) (op : Ledger.Op 6) => match op.action with
      | .transfer _ _ q => !e.deny && q % tick == 0
      | _ => false
    let attempt := execute c k auth acc.1 e.sender e.now e.call
    let next := applyCall c k auth acc.1 e.sender e.now e.call
    (next, fields next attempt.isSome :: acc.2)
  (attempts.foldl go (initial l, [])).2.reverse
"""


def encode(value):
    if isinstance(value, tuple):
        return "⟨" + ",".join(map(encode, value)) + "⟩"
    return str(value).lower()


def lean_trace(tick, k, attempts):
    def event(e):
        cfg = f"some {encode(e.controls)}" if e.controls else "none"
        return f"⟨{e.actor},{e.now},{encode(e.deny)},.{e.kind} {' '.join(map(encode, e.args))},{cfg}⟩"

    return f"runTrace {tick} {encode(k)} [\n" + ",\n".join(map(event, attempts)) + "]"


class CoverExecution(unittest.TestCase):
    def test_source_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        custody = proof.CUSTODY.read_text()
        proof.check(source, model, custody)
        changes = {
            "": [("CLAIM_WINDOW_SLOTS = 7200", "CLAIM_WINDOW_SLOTS = 1"),
                 ("quantity CoverReservedPayout;", "int CoverReservedPayout;"),
                 ("quantity CoverReserveBalance;", "int CoverReserveBalance;")],
            "assert_owner": [("CoverOwner ==", "CoverOwner !=")],
            "assert_policy_owner": [("== context::authority()", "!= context::authority()")],
            "assert_oracle_authority": [("CoverOracleAuthority", "CoverGuardian")],
            "assert_risk_on": [("CoverWithdrawalOnly == 0", "CoverWithdrawalOnly == 1"),
                               ("CoverAutomationSafeMode == 0", "CoverAutomationSafeMode == 1"),
                               ("CoverAutomationBacklog <=", "CoverAutomationBacklog <")],
            "move_asset": [("source != destination", "source == destination"),
                           ("source: source", "source: destination"), ("destination: destination", "destination: source"),
                           ("amount: amount", "amount: 0")],
            "cover_balance": [("account: CoverAccount", "account: CoverOwner")],
            "track_live_policy": [("CoverLivePolicyCount + 1", "CoverLivePolicyCount + 2")],
            "close_policy": [("CoverReservedPayout >=", "CoverReservedPayout >"),
                             ("CoverReservedPayout - payout", "CoverReservedPayout + payout"),
                             ("index <= last", "index < last"), ("CoverPolicyLiveIndex[moved]", "CoverPolicyLiveIndex[index]"),
                             ("= last - 1;", "= last;"), ("= status;", "= 1;")],
            "policy_expirable": [("!= 1", "== 1"), ("current_slot <= term_end", "current_slot < term_end"),
                                  ("> CoverPolicyLastOracleSlot", ">= CoverPolicyLastOracleSlot"),
                                  ("2 * CoverOracleStaleSlots", "CoverOracleStaleSlots")],
            "apply_oracle_observation": [
                ("assert_oracle_authority();", ""), ("status_flags == 0", "status_flags != 0"),
                ("attestation_hash > 0", "attestation_hash >= 0"), ("current_slot >= oracle_slot", "current_slot > oracle_slot"),
                ("<= CoverOracleStaleSlots", "< CoverOracleStaleSlots"), ("oracle_slot > prior_slot", "oracle_slot >= prior_slot"),
                ("< CoverPolicyLowerBound", "<= CoverPolicyLowerBound"), ("> CoverPolicyUpperBound", ">= CoverPolicyUpperBound"),
                ("oracle_slot - prior_slot <=", "oracle_slot - prior_slot >="), ("elapsed >=", "elapsed >"),
                ("count + 1 >=", "count + 1 >"), ("<= registration_slot", "< registration_slot"),
                ("CoverPolicyClaimableSlot[policy_id] = current_slot", "CoverPolicyClaimableSlot[policy_id] = oracle_slot"),
            ],
            "pay_claim": [
                ("== 2", "== 1"), ("== zero_quantity()", "!= zero_quantity()"), ("payout > zero", "payout >= zero"),
                ("destination: CoverPolicyOwner.get(policy_id)", "destination: context::authority()"),
                ("status: 3", "status: 2"), ("CoverSettledPayouts + payout", "CoverSettledPayouts - payout"),
                ("CoverPolicyClaimPayout[policy_id] = payout", "CoverPolicyClaimPayout[policy_id] = 0"),
                ("return payout", "return zero_quantity()"),
                ("CoverReserveBalance >= payout", "CoverReserveBalance > payout"),
                ("CoverReserveBalance - payout", "CoverReserveBalance + payout"),
                ("CoverLastPaidSlot = context::block_height();", ""),
            ],
            "configure_oracle_stale_slots": [("stale_slots >= CoverOracleStaleSlots", "stale_slots <= CoverOracleStaleSlots")],
            "configure_product_terms": [("assert_owner();", ""), ("min_premium_rate_bps >= 1", "min_premium_rate_bps >= 0")],
            "fund_reserve": [("amount > zero", "amount >= zero"), ("destination: CoverAccount", "destination: CoverOwner"),
                             ("CoverReserveBalance + amount;", "CoverReserveBalance;")],
            "withdraw_surplus": [("assert_owner();", ""), ("= CoverReservedPayout + amount", "= CoverReservedPayout"),
                                 ("CoverLastPaidSlot != context", "CoverLastPaidSlot == context"),
                                 ("balance > recorded", "balance < recorded"), ("recorded >= required", "balance >= required"),
                                 ("&& balance >= required", "|| balance >= required"), ("= recorded - amount;", "= recorded;"),
                                 ("destination: recipient", "destination: CoverOwner")],
            "register_policy": [
                ("assert_risk_on();", ""), ("CoverTermsConfigured == 1", "CoverTermsConfigured == 0"),
                ("CoverOracleStaleSlots >= 1", "CoverOracleStaleSlots >= 0"),
                ("upper_bound - lower_bound", "upper_bound + lower_bound"), ("payout_amount >=", "payout_amount >"),
                ("definition.numeric_scale.unwrap_or(28)", "28"), ("Rounding::floor", "Rounding::ceil"),
                ("covered_notional > zero", "covered_notional >= zero"),
                ("term_slots >= CoverMinTermSlots", "term_slots > CoverMinTermSlots"),
                ("breach_duration_slots <= term_slots", "breach_duration_slots < term_slots"),
                ("required_observations <= 64", "required_observations < 64"),
                (">= decimal::from_quantity", "> decimal::from_quantity"), ("CoverLivePolicyCount < 64", "CoverLivePolicyCount <= 64"),
                ("assert_reserve_backed();", ""), ("CoverReservedPayout + payout_amount", "CoverReservedPayout + premium_paid"),
                ("cover_balance() + premium_paid", "cover_balance() + payout_amount"),
                ("next_balance >= next_reserved &&", ""), ("CoverReserveBalance = next_balance;", ""),
                ("CoverReserveBalance + premium_paid;", "cover_balance() + premium_paid;"), ("policy_id + 1", "policy_id - 1"),
                ("amount: premium_paid", "amount: payout_amount"), ("= context::authority();", "= CoverOwner;"),
                ("CoverPolicyStatus[policy_id] = 1", "CoverPolicyStatus[policy_id] = 2"), ("return policy_id", "return 0"),
            ],
            "route_claim": [("assert_policy_owner", "assert_policy_exists"), (">= CoverPolicyPayoutAmount", "> CoverPolicyPayoutAmount")],
            "push_claim": [(">= CoverPolicyClaimableSlot", "> CoverPolicyClaimableSlot"), ("+ CLAIM_WINDOW_SLOTS", "- CLAIM_WINDOW_SLOTS")],
            "expire_policy_impl": [("status: 4", "status: 3")],
            "native_lifecycle_tick": [("if policy_expirable", "if !policy_expirable"), ("status: 4", "status: 3")],
        }
        for role, names in (
            ("Admin", ("configure_product_terms", "configure_oracle_stale_slots")),
            ("Entry", ("record_observation", "expire_policy")),
            ("AssetOps", ("fund_reserve", "withdraw_surplus", "register_policy", "route_claim", "push_claim", "native_lifecycle_tick")),
        ):
            for name in names:
                changes.setdefault(name, []).append((f"authorize({role})", "authorize(anyone)"))
        for name, edits in changes.items():
            start, marker, tail = source.partition("fn " + name + "(" if name else "seiyaku")
            for old, new in edits:
                with self.subTest(function=name, fragment=old):
                    self.assertIn(old, tail.partition("fn ")[0])
                    with self.assertRaises(ValueError):
                        proof.check(start + marker + tail.replace(old, new, 1), model, custody)
        with self.assertRaises(ValueError):
            proof.check(source.replace("CoverNextPolicyId = 1", "CoverNextPolicyId = 0"), model, custody)
        with self.assertRaises(ValueError):
            proof.check(source.replace("view fn main", "kotoage fn main"), model, custody)

    def test_model_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        custody = proof.CUSTODY.read_text()
        self.assertIn("now ≥ x.ready + 3600", proof.project(source.replace("7200;", "3600;")))
        self.assertIn("s.live ≤ 64", proof.project(source.replace("CoverLivePolicyCount < 64", "CoverLivePolicyCount <= 64")))
        for old, new in (
            ("s.book.length + 1", "s.book.length"), ("s.book[id - 1]?", "s.book[id]?"),
            ("src ≠ dst", "src = dst"), ("a.payout / c.tick", "a.payout / 1"),
            ("k.oracle = actor", "k.oracle ≠ actor"), ("o.slot > x.opened", "o.slot ≥ x.opened"),
            ("o.price > x.terms.upper", "o.price ≥ x.terms.upper"), ("x.track.count > 0", "x.track.count ≥ 0"),
            ("x.opened + x.terms.term", "x.opened"), ("ready := now", "ready := o.slot"),
            ("2 * (k.stale : Int)", "k.stale"), ("now ≥ x.ready + 7200", "now > x.ready + 7200"),
            ("x.owner = actor", "x.owner ≠ actor"), ("status := 3", "status := 2"),
            ("s.reserved - q", "s.reserved + q"), ("s.live - 1", "s.live"),
            ("s.settled + q", "s.settled - q"), ("c.owner = actor", "c.owner ≠ actor"),
            ("actor c.vault q", "actor c.owner q"), ("c.vault dst q", "c.vault actor q"),
            ("a.premium * 10000", "a.premium * 1000"), ("s.live < 64", "s.live ≤ 64"),
            ("s.reserved + a.payout", "s.reserved + a.premium"), ("actor c.vault a.premium", "actor c.owner a.premium"),
            ("x.paid = 0", "x.paid > 0"), ("c.vault x.owner", "c.vault actor"),
            ("close s id x true", "close s id x false"), ("close s id x false s.ledger", "close s id x true s.ledger"),
            ("now call).getD s", "now call).getD t"),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1), custody)
        for old, new in (
            ("b.paid ≠ slot ∧ seen > b.recorded", "seen > b.recorded"), ("then seen else b.recorded", "then b.held else b.recorded"),
            ("b.recorded + premium ≥ b.reserved + payout ∧ ", ""), ("b.recorded ≥ payout ∧ ", ""),
            ("b.recorded - payout, b.reserved", "b.recorded, b.reserved"), ("∧ seen ≥ b.reserved + q", "∧ b.held ≥ b.reserved + q"),
            ("adopted seen slot b - q, b.reserved, slot", "adopted seen slot b - q, b.reserved, b.paid"),
        ):
            with self.subTest(custody=old):
                self.assertIn(old, custody)
                with self.assertRaises(ValueError):
                    proof.check(source, model, custody.replace(old, new, 1))

    def test_policy_traces(self):
        build_lean_modules("SoraSwap.CoverExecution")
        cases = list(examples())
        runs = [lean_trace(*case) for case in cases]
        code = PROGRAM + "#eval [\n" + ",\n".join(runs) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=code, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for i, (case, outcomes) in enumerate(zip(cases, json.loads(result.stdout), strict=True)):
            for event, actual, expected in zip(case[2], outcomes, reference(*case), strict=True):
                with self.subTest(trace=i, event=event):
                    self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
