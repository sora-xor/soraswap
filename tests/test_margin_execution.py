"""Kernel-built portfolio margin execution against an independent rational ledger."""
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
import check_margin_execution as proof
from lean_test_support import build_lean_modules

U = 10**28
BPS = 10000 * U


class Case(NamedTuple):
    weight: int = BPS
    threshold: int = 8000 * U
    tick: int = 1
    collateral: int = 8 * U
    exposure: int = 10 * U
    approval: int = 12 * U
    penalty: int = 700 * U
    bump: int = 0
    q: int = U
    controller: int = 1
    owner: int = 2
    admin: int = 1
    user: int = 2
    operator: int = 1
    deny: int = 0


def examples():
    c = Case()
    for field, values in (
        ("collateral", (0, 1, 7 * U, 8 * U - 1, 8 * U, 8 * U + 1, 9 * U, 14 * U, 14 * U + 1)),
        ("exposure", (0, U, 10 * U - 1, 10 * U + 1, 12 * U, 12 * U + 1)),
        ("approval", (0, 10 * U - 1, 10 * U)), ("threshold", (1, 8000 * U + 1, BPS)),
        ("weight", (1, BPS - 1)), ("bump", (1, U, 6 * U, 6 * U + 1)),
        ("q", (0, 1, 8 * U, 9 * U, 10 * U, 10 * U + 1)),
        ("admin", (0, 2)), ("user", (0, 1, 3)), ("operator", (0, 2)),
    ):
        for value in values:
            yield c._replace(**{field: value})
    for controller in range(4):
        for penalty in (0, 1, 2000 * U, 2000 * U + 1):
            yield c._replace(controller=controller, operator=controller, admin=controller,
                             penalty=penalty, collateral=3 * U)
    for deny in (1, 2, 3):
        yield c._replace(deny=deny, collateral=9 * U)
        yield c._replace(deny=deny, collateral=7 * U)
    yield c._replace(owner=0, user=0)
    yield c._replace(owner=1, user=1, collateral=4 * U)
    yield c._replace(user=3, bump=U)
    # Inexact products take the shifted recalc branch. Test very small
    # exposure where the unshifted denominator would floor to zero.
    for scale in (0, 1, 6, 18, 27, 28):
        tick = 10 ** (28 - scale)
        for weight, exposure in ((1, 1), (2345 * U + 7, 2 * U + 1), (BPS - 1, 11 * U + 7)):
            for q in (1, tick):
                yield c._replace(tick=tick, weight=weight, exposure=exposure, q=q)
        yield c._replace(tick=tick, collateral=U + 1)


def reference(c):
    def health(col, exp):
        if not exp:
            return BPS
        return math.floor(Fraction(col * BPS**2, exp * c.weight))

    # One unrelated account key holds three units from ledger account 3.
    cash = [7 * U, 11 * U, 14 * U, 14 * U]
    changed = c.admin == c.controller and c.penalty <= 2000 * U
    penalty = c.penalty if changed else 500 * U
    flags = [int(changed)]
    owner, col, exposure, approval = None, 0, 0, 0
    for who, amount, denied in ((c.owner, c.collateral, c.deny == 1), (c.user, c.bump, False)):
        paid = (not denied and who != 0 and owner in (None, who) and 0 < amount <= cash[who]
                and amount % c.tick == 0)
        flags.append(int(paid))
        if paid:
            owner = who
            col += amount
            cash[who] -= amount
            cash[0] += amount
    consent = owner == c.user
    if consent:
        approval = c.approval
    lock = c.operator == c.controller and 0 < c.exposure <= approval
    if lock:
        exposure = c.exposure
    flags.extend([int(consent), int(lock)])

    def snapshot(wallet, held, debt, limit, count=0):
        fields = [] if owner is None else [owner, held, debt, limit, health(held, debt), count]
        return [penalty, sum(wallet), *wallet, 2, 2, held + 3 * U, *fields, 3, 3 * U, 0, 0, BPS, 0]

    base = snapshot(cash, col, exposure, approval)
    q = c.q
    revise = consent and q >= exposure
    lower = snapshot(cash, col, exposure, q) if revise else base
    withdraw = (consent and 0 < q <= col and q % c.tick == 0 and c.deny != 2
                and health(col - q, exposure) >= c.threshold)
    paid = cash.copy()
    if withdraw:
        paid[0] -= q
        paid[c.user] += q
    take = snapshot(paid, col - q, exposure, approval) if withdraw else base
    release = c.operator == c.controller and 0 < q <= exposure
    unlocked = snapshot(cash, col, exposure - q, approval) if release else base

    owed = Fraction(exposure * (BPS + penalty), BPS)
    seized = min(col, math.floor(owed / c.tick) * c.tick)
    liquidate = health(col, exposure) < c.threshold and (not seized or c.deny != 3)
    final = base
    again = []
    if liquidate:
        assert seized == col
        wallet = cash.copy()
        wallet[0] -= seized
        wallet[c.controller] += seized
        final = snapshot(wallet, 0, 0, approval, 1)
        # A new lock may use the retained approval. With no collateral
        # there is no ledger instruction, even if the host denies transfers.
        again = snapshot(wallet, 0, 0, approval, 2)
    flags.extend([int(revise), int(withdraw), int(release), int(liquidate), seized])
    return [flags, base, lower, take, unlocked, final, again]


PROGRAM = """
import SoraSwap.MarginExecution
open SoraSwap SoraSwap.MarginExecution SoraSwap.MarginExecution.Projection

def fields (s : State 4 2) : List Nat :=
  let l := s.ledger
  let entry := fun i => match s.account i with
    | some a => [a.owner.val, a.collateral, a.exposure, a.approval, a.healthBps, a.liquidations]
    | none => []
  [s.penalty, l.supply 7, l.balance 7 0, l.balance 7 1, l.balance 7 2, l.balance 7 3,
    l.supply 8, l.balance 8 1, outstanding s.account] ++ entry 0 ++ entry 1

def evaluate (weight threshold tick collateral exposure approval penalty bump q : Nat)
    (controller owner admin user operator : Fin 4) (deny : Nat) : List (List Nat) :=
  let c : Config 4 := ⟨controller,0,7,weight,threshold,tick⟩
  let l : Ledger.State 4 := ⟨fun _ => .closed,
    fun x => if x == 7 then 46 * 10^28 else if x == 8 then 2 else 0,
    fun x i => if x == 7 then (if i == 0 then 4 else if i == 1 then 11 else if i == 2 then 14 else 17) * 10^28
      else if x == 8 && i == 1 then 2 else 0⟩
  let auth := fun (denyNow : Bool) => fun (_ : Ledger.State 4) (op : Ledger.Op 4) =>
    match op.action with
    | .transfer _ _ amount => !denyNow && amount % tick == 0
    | _ => false
  let original : State 4 2 := initial l
  let start := applyCall c (auth false) original 1 3 (.deposit (3 * 10^28))
  let changed := setPenalty c start admin penalty
  let s := changed.getD start
  let opened := execute c (auth (deny == 1)) s 0 owner (.deposit collateral)
  let t := opened.getD s
  let extra := execute c (auth false) t 0 user (.deposit bump)
  let u := extra.getD t
  let consent := execute c (auth false) u 0 user (.approve approval)
  let v := consent.getD u
  let lock := execute c (auth false) v 0 operator (.lock exposure)
  let base := lock.getD v
  let revise := execute c (auth false) base 0 user (.approve q)
  let take := execute c (auth (deny == 2)) base 0 user (.withdraw q)
  let release := execute c (auth false) base 0 operator (.release q)
  let liq := execute c (auth (deny == 3)) base 0 3 .liquidate
  let nominal := match base.account 0 with
    | none => 0
    | some a => Markets.Margin.seize a.collateral a.exposure base.penalty tick
  let again := match liq with
    | none => []
    | some out =>
      if (execute c (auth false) out 0 3 .liquidate).isSome then [999] else
      let relock := applyCall c (auth false) out 0 controller (.lock 1)
      fields (applyCall c (auth true) relock 0 3 .liquidate)
  [[changed.isSome.toNat, opened.isSome.toNat, extra.isSome.toNat, consent.isSome.toNat,
    lock.isSome.toNat, revise.isSome.toNat, take.isSome.toNat, release.isSome.toNat, liq.isSome.toNat, nominal],
    fields base, fields (revise.getD base), fields (take.getD base), fields (release.getD base),
    fields (liq.getD base), again]
"""


class MarginExecution(unittest.TestCase):
    def test_contract_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        controller = "assert_market_owner(market_id: market_id);"
        holder = "assert_account_owner(account_key: account_key);"
        market = "assert_account_market(market_id: market_id, account_key: account_key);"
        refresh = "recalc(account_key: account_key);"
        changes = {
            "": [("PENALTY_BPS = 500", "PENALTY_BPS = 0"), ("PENALTY_BPS = 2_000", "PENALTY_BPS = 3_000"),
                 ("quantity> AccountCollateral;", "int> AccountCollateral;")],
            "assert_market_exists": [("MarketOwner.contains", "AccountOwner.contains")],
            "market_owner": [("MarketOwner.get", "MarketCollateralVault.get")],
            "assert_market_owner": [("== context::authority()", "!= context::authority()")],
            "assert_account_exists": [("AccountMarket.contains", "AccountOwner.contains")],
            "account_market": [("AccountMarket.get", "AccountOwner.get")],
            "assert_account_market": [("== market_id", "== account_key")],
            "assert_account_owner": [("owner == context::authority()", "owner != context::authority()")],
            "move_market_collateral": [
                ("MarketCollateralVault.contains", "MarketOwner.contains"),
                ("source != destination", "source == destination"),
                ("source: source", "source: destination"), ("destination: destination", "destination: source"),
                ("asset_definition: collateral_asset", "asset_definition: coin"), ("amount: amount", "amount: 0"),
            ],
            "liquidation_penalty": [("DEFAULT_LIQUIDATION", "MAX_LIQUIDATION")],
            "liquidation_seizure": [
                ("10_000 + liquidation_penalty", "10_000 - liquidation_penalty"),
                ("divisor: 10_000", "divisor: 1"), ("definition.numeric_scale.unwrap_or(28)", "28"),
                ("Rounding::floor", "Rounding::ceil"), ("owed > collateral", "owed < collateral"),
            ],
            "recalc": [
                ("exposure == 0", "exposure != 0"), ("100_000_000", "10_000"),
                ("denominator != amount", "denominator == amount"), ("Rounding::ceil", "Rounding::floor"),
                (str(U), str(U // 10)), ("amount * (risk_weight * shift)", "amount * risk_weight"),
                ("numerator_factor * shift", "numerator_factor / shift"),
                ("divisor: denominator", "divisor: exposure"), ("scale: 28", "scale: 18"),
            ],
            "register_market": [
                ("!MarketOwner.contains", "MarketOwner.contains"), ("risk_weight_bps > 0", "risk_weight_bps >= 0"),
                ("risk_weight_bps <= 10_000", "risk_weight_bps <= 20_000"),
                ("liquidation_threshold_bps <= 10_000", "liquidation_threshold_bps < 10_000"),
                ("= collateral_vault;", "= context::authority();"), ("= collateral_asset;", "= other;"),
            ],
            "set_liquidation_penalty": [(controller, ""), ("penalty_bps >= 0", "penalty_bps > 0"),
                                        ("penalty_bps <= MAX", "penalty_bps >= MAX")],
            "deposit_collateral": [
                ("ensures(amount > 0)", "ensures(amount >= 0)"),
                ("&& who != context::authority()", "&& who == context::authority()"),
                (holder, ""), (market, ""), ("AccountMarket[account_key] = market_id", "AccountMarket[account_key] = account_key"),
                ("!= collateral_vault", "== collateral_vault"), ("destination: collateral_vault", "destination: context::authority()"),
                ("+ amount;", "- amount;"), (refresh, ""),
            ],
            "withdraw_collateral": [
                ("who == context::authority()", "who != context::authority()"),
                ("old(ledger::asset::total_supply(asset_definition: coin))", "0"),
                (holder, ""), ("collateral >= amount", "collateral > amount"), ("collateral - amount", "collateral + amount"),
                (refresh, ""), (">= threshold", "> threshold"), ("source: collateral_vault", "source: context::authority()"),
                ("destination: context::authority()", "destination: collateral_vault"),
            ],
            "approve_exposure": [(holder, ""), (market, ""), ("max_exposure >=", "max_exposure >"),
                                 ("= max_exposure;", "= 0;")],
            "lock_exposure": [(controller, ""), (market, ""), ("exposure_delta > 0", "exposure_delta >= 0"),
                              ("+ exposure_delta", "- exposure_delta"), ("exposure <=", "exposure >="), (refresh, "")],
            "release_exposure": [(controller, ""), ("exposure >=", "exposure >"),
                                 ("exposure - exposure_delta", "exposure + exposure_delta"), (refresh, "")],
            "liquidate_account": [
                ("? result : 0", "? 0 : result"),
                ("&& who == MarketOwner.get", "&& who == MarketCollateralVault.get"),
                ("health < threshold", "health <= threshold"), ("collateral - seized", "collateral + seized"),
                ("AccountExposure[account_key] = 0", "AccountExposure[account_key] = 1"),
                ("AccountHealthBps[account_key] = 10_000", "AccountHealthBps[account_key] = 0"),
                ("+ 1;", "- 1;"), ("seized > 0", "seized >= 0"),
                ("destination: market_owner(market_id: market_id)", "destination: context::authority()"),
                ("amount: seized", "amount: collateral"), ("return seized", "return collateral"),
            ],
        }
        for role, names in (
            ("Admin", ("register_market", "set_liquidation_penalty")),
            ("Entry", ("lock_exposure", "release_exposure")),
            ("AssetOps", ("deposit_collateral", "withdraw_collateral", "approve_exposure", "liquidate_account")),
        ):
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
        self.assertIn("x.healthBps ≤ c.threshold", proof.project(source.replace("health < threshold", "health <= threshold")))
        for old, new in (
            ("src : Fin n\n  dst", "dst : Fin n\n  src"), ("actor call).getD s", "actor call).getD t"),
            ("0 < c.weight", "0 ≤ c.weight"), ("q ≤ 2000 * S", "q ≤ 2001 * S"),
            ("den ≠ Pricing.up", "den = Pricing.up"), ("* S / product", "/ product"),
            ("actor ≠ c.vault", "actor = c.vault"), ("actor, c.vault, q", "actor, actor, q"),
            ("y.healthBps ≥", "x.healthBps ≥"), ("y, c.vault, actor", "y, actor, c.vault"),
            ("q ≥ x.exposure", "q > x.exposure"), ("next ≤ x.approval", "q ≤ x.approval"),
            ("x.exposure - q", "x.exposure + q"), ("x.exposure penalty c.tick", "x.exposure 0 c.tick"),
            ("x.healthBps <", "x.healthBps ≤"), ("x.liquidations + 1", "x.liquidations"),
            ("c.vault, c.controller", "c.vault, actor"), ("u.src u.dst", "u.dst u.src"),
            ("if j = id", "if j ≠ id"), ("put s id u.next", "s.account"),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))

    def test_account_book_and_collateral(self):
        build_lean_modules("SoraSwap.MarginExecution")
        cases = list(examples())
        program = PROGRAM + "#eval [\n" + ",\n".join(
            "evaluate " + " ".join(map(str, case)) for case in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, actual in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(actual, reference(case))


if __name__ == "__main__":
    unittest.main()
