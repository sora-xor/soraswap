"""Referral ledger conformance on synthetic names, accounts and reward units."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_referral_execution as proof
from lean_test_support import build_lean_modules


# Action, name, actor, amount or parent, missing definition, ledger refusal.
TRACE = [
    (2, 0, 1, 100, 0, 0), (3, 0, 1, 0, 0, 0),
    (1, 2, 2, 0, 0, 0), (1, 0, 1, 0, 0, 0),
    (0, 0, 1, 0, 0, 0), (1, 1, 2, 0, 0, 0), (1, 2, 2, 1, 0, 0),
    (0, 1, 3, 0, 0, 0), (1, 0, 1, 2, 0, 0),
    (2, 1, 3, 100, 1, 0), (2, 1, 3, 100, 0, 1), (2, 1, 0, 100, 0, 0),
    (2, 1, 3, 1100, 0, 0), (2, 1, 3, 0, 0, 0), (2, 1, 3, 11, 0, 0),
    (2, 1, 3, 10, 0, 0), (3, 0, 1, 0, 0, 0), (2, 1, 3, 120, 0, 0),
    (2, 0, 1, 100, 0, 0), (2, 2, 3, 130, 0, 0), (3, 1, 1, 0, 0, 0),
    (3, 1, 2, 0, 0, 1), (3, 1, 2, 0, 0, 0), (3, 1, 2, 0, 0, 0),
    (3, 2, 2, 0, 0, 0), (3, 0, 1, 0, 0, 0), (2, 1, 3, 100, 0, 0),
    (3, 0, 1, 0, 0, 0), (3, 1, 2, 0, 0, 0),
    (0, 3, 0, 0, 0, 0), (2, 3, 1, 100, 0, 0), (3, 3, 0, 0, 0, 0),
    (1, 4, 1, 3, 0, 0), (2, 4, 1, 200, 0, 0), (3, 3, 0, 0, 0, 0),
]
SHARES = [0, 1, 3333, 5000, 9999, 10000]


def reference(bps, tick):
    balances = [50, 1000, 1000, 1000]
    records = [[0] * 6 for _ in range(5)]

    def credit(key, amount):
        records[key][2] += amount
        records[key][3] += amount

    for action, index, actor, value, missing, refused in TRACE:
        owner, link, pending, earned, paid, count = records[index]
        ok = False
        if action < 2:
            if not owner and (not action or (value != index and records[value][0])):
                records[index][:2] = [actor + 1, value + 1 if action else 0]
                ok = True
        elif action == 2:
            if (owner and not missing and not refused and actor and 0 < value <= balances[actor]
                    and value % tick == 0):
                balances[actor] -= value
                balances[0] += value
                if link:
                    direct = int(Fraction(value * bps, 10000 * tick)) * tick
                    credit(index, direct)
                    credit(link - 1, value - direct)
                else:
                    credit(index, value)
                ok = True
        elif actor and actor + 1 == owner and pending >= 20 and not refused:
            balances[0] -= pending
            balances[actor] += pending
            records[index][2:] = [0, earned, paid + pending, count + 1]
            ok = True
        assert balances[0] == 50 + sum(row[2] for row in records)
        yield [int(ok), *balances, *[x for row in records for x in row]]


PROGRAM = """import SoraSwap.ReferralExecution
open SoraSwap SoraSwap.ReferralExecution
def begin : Registry 4 5 := initial
  ⟨fun _ => .unlimited, fun a => if a = 0 then 3050 else 0,
    fun a i => if a ≠ 0 then 0 else if i = 0 then 50 else 1000⟩ 5
def observe (ok : Bool) (s : Registry 4 5) : List Nat :=
  ok.toNat :: (List.finRange 4).map (s.ledger.balance 0) ++
    (List.finRange 5).flatMap fun i =>
      let x := s.book i
      [((x.owner.map Fin.val).map (· + 1)).getD 0,
       ((x.parent.map Fin.val).map (· + 1)).getD 0, x.pending, x.earned, x.paid, x.count]
def play (c : Config 4) : Registry 4 5 → List (Nat × Fin 5 × Fin 4 × Nat × Nat × Nat) → List (List Nat)
  | _, [] => []
  | s, (a, i, who, q, missing, deny) :: xs =>
    let action : Call 5 := match a with
      | 0 => .bind none
      | 1 => .bind (some (Fin.ofNat 5 q))
      | 2 => .accrue q (missing == 0)
      | _ => .claim
    let policy : Ledger.Admit 4 := fun _ _ => deny == 0
    let t := applyCall c policy s i who action
    observe (execute c policy s i who action).isSome t :: play c t xs
"""


class ReferralTests(unittest.TestCase):
    def test_history(self):
        build_lean_modules("SoraSwap.ReferralExecution")
        fixtures = [(bps, tick) for bps in SHARES for tick in (1, 10)]
        program = PROGRAM + f"def calls : List (Nat × Fin 5 × Fin 4 × Nat × Nat × Nat) := {TRACE}\n"
        program += "#eval [" + ",".join(
            f"play ⟨0,0,20,{b},{10000-b},{t}⟩ begin calls" for b, t in fixtures) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, actual in zip(fixtures, json.loads(result.stdout), strict=True):
            for j, (observed, expected) in enumerate(zip(actual, reference(*case), strict=True)):
                with self.subTest(case=case, index=j, call=TRACE[j]):
                    self.assertEqual(observed, expected)

    def test_change_detection(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for a, b in [
            ("Name, Name> ParentMember", "Name, int> ParentMember"),
            ("member != parent_member", "member == parent_member"),
            ("assert_member_bound(member: parent_member)", "assert_member_bound(member: member)"),
            ("DirectShareBps = direct_share_bps", "DirectShareBps = parent_share_bps"),
            ("direct_share_bps + parent_share_bps == ", "direct_share_bps + parent_share_bps < "),
            ("ParentMember[member] = parent_member", "ParentMember[member] = member"),
            ("!MemberOwner.contains", "MemberOwner.contains"),
            ("mode: Rounding::floor", "mode: Rounding::ceil"),
            ("divisor: 10_000", "divisor: 1_000"), ("unwrap_or(28)", "unwrap_or(0)"),
            ("scale: scale", "scale: 28"), ("source != destination", "source == destination"),
            ("source: context::authority()", "source: Treasury"),
            ("amount - direct_share", "amount + direct_share"),
            ("amount: parent_share", "amount: direct_share"),
            ("amount: direct_share", "amount: amount"),
            ("amount >= ClaimThreshold", "amount > ClaimThreshold"),
            ("claimant == owner", "claimant != owner"),
            ("destination: claimant", "destination: Treasury"),
            ("Accrued[member] = 0", "Accrued[member] = 1"),
            ("+ 1;", "+ 2;"), ("authorize(AssetOps)", "authorize(Entry)"),
            ("amount > 0", "amount >= 0"),
        ]:
            with self.subTest(source=a):
                self.assertIn(a, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(a, b), model)
        for a in ["q - split c q", "parentOK s.book i p", "creditTo b i q", "pending := 0",
                  "c.threshold ≤ x.pending", "actor ≠ c.treasury", "c.treasury ≠ actor",
                  "c.tick ∣ q", "transfer actor c.treasury q", "put s.book i (cleared x)",
                  "x.count + 1", "x.paid + x.pending", "getD s", "c.direct + c.parent"]:
            with self.subTest(model=a):
                self.assertIn(a, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(a, "0"))


if __name__ == "__main__":
    unittest.main()
