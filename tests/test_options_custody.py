"""Exercise the projected options principal actions on shared settlement accounts."""
from pathlib import Path
import json
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_options_custody as proof
from lean_test_support import build_lean_modules


def scenario(payout, writer, buyer):
    # A call is [action, actor, series, position, units, premium, collateral, deny].
    return [
        [0, 0, 0, 0, 10, 0, 0, 0], [0, writer, 0, 0, 100, 0, 0, 1],
        [0, writer, 0, 0, 100, 0, 0, 0], [0, 4, 0, 0, 200, 0, 0, 0],
        [0, 4, 1, 0, 500, 0, 0, 0], [0, 4, 1, 0, 1, 0, 0, 0],
        [1, 3, 1, 0, 20, 0, 0, 0], [1, 4, 1, 0, 15, 0, 0, 1],
        [4, buyer, 0, 0, 55, 2, 50, 0], [4, 0, 0, 0, 10, 1, 12, 0],
        [4, buyer, 0, 0, 50, 0, 60, 0], [4, buyer, 0, 0, 10, 2, 101, 0],
        [4, buyer, 0, 0, 50, 2, 60, 1], [4, buyer, 0, 0, 50, 2, 60, 0],
        [4, buyer, 1, 1, 200, 7, 250, 0], [4, buyer, 0, 2, 40, 1, 42, 0],
        [1, writer, 0, 0, 2, 0, 0, 0], [1, writer, 0, 0, 1, 0, 0, 0],
        [2, 3, 1, 0, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0, 0],
        [6, 3, 0, 0, 1, 0, 0, 0], [6, 1, 0, 0, 51, 0, 0, 0],
        [6, 1, 0, 0, 50, 0, 0, 0], [6, 1, 0, 0, 1, 0, 0, 0],
        [5, 4, 0, 0, payout, 0, 0, 1], [5, 4, 0, 0, payout, 0, 0, 0],
        [5, 3, 0, 0, 100, 0, 0, 0], [5, 1, 1, 1, 249, 0, 0, 0],
        [2, 3, 1, 0, 0, 0, 0, 1], [2, 3, 1, 0, 0, 0, 0, 0],
        [5, 1, 0, 2, payout, 0, 0, 0], [3, 4, 0, 0, 0, 0, 0, 0],
        [3, 1, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 900, 0, 0, 0],
        [4, 2, 0, 0, 10, 1, 10, 0], [0, 4, 0, 0, 1000, 0, 0, 0],
        [1, 4, 0, 0, 900, 0, 0, 0],
    ]


def reference(calls):
    wallet = [50, 1000, 1000, 1000, 1000]
    # Zero denotes no writer. Account zero is custody and cannot fund itself.
    writers = [0, 0]
    free = [0, 0]
    tickets = {}

    def booked(i):
        return sum(t[2] for t in tickets.values() if t[1] == i and not t[6])

    def aggregates():
        return [sum(t[3] for t in tickets.values()), sum(free),
                sum(t[4] for t in tickets.values()), sum(t[5] for t in tickets.values())]

    for op, who, i, key, amount, premium, collateral, denied in calls:
        def pay(src, dst, q):
            if q == 0:
                return True
            if denied or src == dst or wallet[src] < q:
                return False
            wallet[src] -= q
            wallet[dst] += q
            return True

        ok = False
        if op == 0 and amount and writers[i] in (0, who) and pay(who, 0, amount):
            writers[i] = who
            free[i] += amount
            ok = True
        elif op == 1 and 0 < amount <= free[i] and writers[i] == who and pay(0, who, amount):
            free[i] -= amount
            ok = True
        elif op in (2, 3) and (op == 2 or who == 1) and not booked(i) and pay(0, writers[i], free[i]):
            free[i] = 0
            ok = True
        elif (op == 4 and key not in tickets and 0 < amount <= collateral <= free[i]
              and premium and pay(who, 0, premium)):
            tickets[key] = [who, i, amount, collateral, premium, 0, 0]
            free[i] += premium - collateral
            ok = True
        elif op == 5 and key in tickets and not tickets[key][6]:
            buyer, i, _, lock, _, _, _ = tickets[key]
            actual = min(amount, lock)
            if pay(0, buyer, actual):
                free[i] += lock - actual
                tickets[key][3] = 0
                tickets[key][5:] = [actual, 1]
                ok = True
        elif op == 6 and who == 1 and 0 < amount <= wallet[0] - sum(aggregates()[:2]) and pay(0, 4, amount):
            ok = True
        if not booked(i) and not free[i]:
            writers[i] = 0
        assert wallet[0] >= sum(aggregates()[:2])
        yield [int(ok), *wallet, *aggregates(), *writers, *free, booked(0), booked(1),
               *(v for j in range(3) for v in tickets.get(j, [0]*7))]


PROGRAM = """import SoraSwap.OptionsCustody
open SoraSwap SoraSwap.OptionsCustody SoraSwap.OptionsCustody.Projection
def start : Factory 5 2 3 := empty
  ⟨fun _ => .unlimited, fun a => if a = 0 then 4050 else 0,
    fun a i => if a ≠ 0 then 0 else if i = 0 then 50 else 1000⟩ 2 3
def snapshot (ok : Bool) (s : Factory 5 2 3) : List Nat :=
  let b := s.book
  let rows := (List.finRange 2).map b.seats
  [ok.toNat] ++ (List.finRange 5).map (s.ledger.balance 0) ++
    [b.reserved, b.free, b.premiums, b.settled] ++
    rows.map (fun x => (x.writer.getD 0).val) ++ rows.map Seat.free ++ rows.map Seat.notional ++
    (List.finRange 3).flatMap fun k =>
      match b.positions k with
      | none => List.replicate 7 0
      | some x => [x.buyer.val, x.series.val, x.notional, x.locked, x.premium, x.paid, x.closed.toNat]
def play : Factory 5 2 3 → List (List Nat) → List (List Nat)
  | s, [op, who, i, k, q, cost, lock, denied] :: xs =>
    let c : Config 5 := ⟨0,1,0⟩
    let a : Ledger.Admit 5 := fun _ _ => denied == 0
    let action : Call (n := 5) 2 3 := match op with
      | 0 => .fund (Fin.ofNat 2 i) q
      | 1 => .withdraw (Fin.ofNat 2 i) q
      | 2 | 3 => .refund (Fin.ofNat 2 i) (op == 3)
      | 4 => .buy (Fin.ofNat 2 i) (Fin.ofNat 3 k) q cost lock
      | 5 => .close (Fin.ofNat 3 k) q
      | _ => .surplus 4 q
    let t := applyCall c a s (Fin.ofNat 5 who) action
    snapshot (execute c a s (Fin.ofNat 5 who) action).isSome t :: play t xs
  | _, _ => []
"""


class OptionsCustodyTests(unittest.TestCase):
    def test_histories(self):
        build_lean_modules("SoraSwap.OptionsCustody")
        fixtures = [(p, buyer) for p in (0, 1, 41, 42, 59, 60, 61, 9999) for buyer in (2, 3, 4)]
        # Use the same trace for each payout and buyer with Lean parameters.
        pattern = str(scenario("payout", 2, "buyer")).replace("'payout'", "payout").replace("'buyer'", "buyer")
        output = [f"play start (inputs {p} {buyer})" for p, buyer in fixtures]
        program = PROGRAM + f"def inputs (payout buyer : Nat) : List (List Nat) := {pattern}\n"
        program += "#eval [" + ",\n".join(output) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1000] + result.stderr)
        for (p, buyer), actual in zip(fixtures, json.loads(result.stdout), strict=True):
            trace = scenario(p, 2, buyer)
            for j, (observed, expected) in enumerate(zip(actual, reference(trace), strict=True)):
                with self.subTest(payout=p, buyer=buyer, index=j, call=trace[j]):
                    self.assertEqual(observed, expected)

    def test_projected_operations(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        custody = proof.CUSTODY.read_text()
        proof.check(source, model, custody)
        for a, b in [
            ("source != destination", "source == destination"),
            ("amount: payout", "amount: collateral"), ("collateral - payout", "collateral + payout"),
            ("left: desired_payout", "left: collateral"),
            ("SeriesWriter.remove(series_id)", "SeriesWriter.remove(position_id)"),
            ("SeriesWriter[series_id] = writer", "SeriesWriter[series_id] = OptFactoryAccount"),
            ("writer == context::authority()", "writer != context::authority()"),
            ("amount: premium", "amount: collateral"), ("amount: free", "amount: amount"),
            ("amount: collateral);", "amount: premium);"),
            ("OptFactoryPremiumAccrued + premium", "OptFactoryPremiumAccrued - premium"),
            ("OptFactoryReservedCollateral + collateral", "OptFactoryReservedCollateral - collateral"),
            ("free >= amount", "free > amount"), ("assert_custody_backed();", ""),
            ("PositionStatus[position_id] = 2", "PositionStatus[position_id] = 1"),
            ("PositionOwner[position_id] = context::authority()", "PositionOwner[position_id] = OptFactoryOwner"),
            ("NextPositionId = position_id + 1", "NextPositionId = position_id"),
            ("open_notional - notional", "open_notional + notional"),
            ("authorize(AssetOps)", "authorize(Entry)"),
            ("OptFactoryLifecycleLastProcessed = processed;", "OptFactoryWriterFreeCollateral = zero_quantity();"),
            ("state StateMap<int, quantity> OptFactorySeriesFreeCollateral",
             "state StateMap<int, int> OptFactorySeriesFreeCollateral"),
            ("OptFactoryLastPaidSlot = context::block_height();", ""),
            ("OptFactoryLastPaidSlot != context::block_height()", "OptFactoryLastPaidSlot == context::block_height()"),
            ("OptFactoryLastPaidSlot = -1", "OptFactoryLastPaidSlot = 0"),
            ("pay_from_custody(destination: recipient, amount: amount)",
             "move_settlement_asset(source: OptFactoryAccount, destination: recipient, amount: amount)"),
        ]:
            with self.subTest(source=a):
                self.assertIn(a, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(a, b), model, custody)
        for a in ("sync → who = c.owner", "b.positions key = none", "pay c auth s.ledger leg",
                  "leg.account = c.factory", "x.free - lock + premium", "pos.locked - payout",
                  "min desired pos.locked", "x.writer.getD c.factory", "pos.buyer", "q ≤ x.free",
                  "premium ∧ q ≤ lock", "b.settled + payout", "ledger.balance c.asset c.factory",
                  "getD s", "withdraw i q", "put b.positions key (some done)"):
            with self.subTest(model=a):
                self.assertIn(a, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(a, "0"), custody)
        for a in ("b.owed ≥ q", "b.owed - q, slot⟩ else none\n  | .withdraw", "b.paid ≠ slot ∧ seen ≥ b.owed + q",
                  "⟨b.held - q, b.owed, slot⟩", "owed := b.owed + q"):
            with self.subTest(custody=a):
                self.assertIn(a, custody)
                with self.assertRaises(ValueError):
                    proof.check(source, model, custody.replace(a, "0"))


if __name__ == "__main__":
    unittest.main()
