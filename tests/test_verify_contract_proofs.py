"""Negative controls for verification coverage and report acceptance."""
import copy
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import verify_contract_proofs as proofs
import proof_clauses
import check_bin_ledger
import check_farm_ledger
import check_n3x
from contract_projection import permission_tokens, reviewed_tokens, separate


class ContractProofs(unittest.TestCase):
    def test_match_original_clauses_and_inlined_proofs(self):
        source = """seiyaku Example {
  fn local() {
    prove(ledger::asset::balance(account: a, asset_definition: b) >= 0);
    for i in range(3) invariant(i <= 3) {}
  }
  // ensures(false)
  kotoage fn pay() authorize(AssetOps)
    ensures(result > 0)
    ensures( /* ) */ result == old(value))
  { let text = "prove(false)"; local(); }
}"""
        path = Path("contracts/example.ko")
        calls = {"local": [], "pay": ["local"]}

        def claim(kind, line, title):
            column = 1 + source.splitlines()[line - 1].index(title)
            return dict(kind=kind, status="proved", title=title,
                        location=dict(file=str(path), line=line, column=column))

        checks = [claim("prove", 3, "ledger::asset::balance(account: a, asset_definition: b) >= 0"),
                  claim("loop-entry", 4, "i <= 3"), claim("loop-step", 4, "i <= 3")]
        local = dict(kind="fn", name="local", obligations=checks)
        a, b = claim("ensures", 8, "result > 0"), claim("ensures", 9, "result == old(value)")
        pay = dict(kind="kotoage", name="pay", obligations=checks + [a, b, a, b])

        def review(units, edges=calls, writer="local", op="transfer"):
            return proof_clauses.check("a.example", path, source, units, edges,
                                       {writer: [op + "(...)"]})

        checked = review([local, pay])
        self.assertEqual(checked.clauses, 4)
        self.assertEqual(checked.posts["a.example.pay"],
                         proof_clauses.Postconditions((3, 4), (3, 4, 3, 4), False, False, True))
        for replacement in ([a, a, a, b], [a, b, b, a], [a, b, a],
                            [dict(a, title="result >= 0"), b], [dict(a, kind="prove"), b],
                            [dict(a, status="unknown"), b],
                            [dict(a, location=dict(a["location"], column=1)), b],
                            [dict(a, location=dict(a["location"], file="other.ko")), b]):
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                review([local, dict(pay, obligations=checks + replacement)])
        with self.assertRaisesRegex(ValueError, "unmatched prove"):
            review([local, pay], {"local": [], "pay": []})
        # An inlined check cannot substitute for the loop owner's own step proof.
        with self.assertRaisesRegex(ValueError, "missing source obligations"):
            review([dict(local, obligations=checks[:-1]), pay])
        with self.assertRaisesRegex(ValueError, "unmatched ensures"):
            review([dict(local, obligations=checks + [a]), pay])
        with self.assertRaisesRegex(ValueError, "no balance claim of its own"):
            review([local, pay], writer="pay")
        with self.assertRaisesRegex(ValueError, "no total_supply claim of its own"):
            review([local, pay], op="mint")
        with self.assertRaisesRegex(ValueError, "preconditions"):
            proof_clauses.annotations(source.replace("ensures(result", "requires(false) ensures(result"))

    def test_contract_invariants_and_private_preconditions(self):
        source = """seiyaku Example {
  invariant backed(Held >= Owed,);
  hajimari() { Held = 0; }
  fn end(int paid)
    requires(paid >= 0)
    requires(Held >= paid,)
    ensures(Held == old(Held) - paid)
  { Held = Held - paid; }
  kotoage fn pay(int paid)
    ensures(result > 0)
  { end(paid); end(paid); }
  kotoage fn pause() { Paused = 1; }
  view fn held() -> int { return Held; }
}"""
        path = Path("contracts/example.ko")
        calls = {"hajimari": [], "end": [], "pay": ["end", "end"], "pause": [], "held": []}

        def claim(kind, line, body, title=None):
            column = 1 + source.splitlines()[line - 1].index(body)
            return dict(kind=kind, status="proved", title=title or body,
                        location=dict(file=str(path), line=line, column=column))

        def unit(kind, name, *claims):
            return dict(kind=kind, name=name, obligations=list(claims))

        backed = claim("invariant", 2, "Held >= Owed", "backed: Held >= Owed")
        first = claim("precondition", 5, "paid >= 0", "end: paid >= 0")
        second = claim("precondition", 6, "Held >= paid", "end: Held >= paid")
        spent = claim("ensures", 7, "Held == old(Held) - paid")
        result = claim("ensures", 10, "result > 0")
        start, end = unit("hajimari", "hajimari", backed), unit("fn", "end", spent)
        entered = [first, second, first, second]
        pay, pause = unit("kotoage", "pay", *entered, result, backed), unit("kotoage", "pause", backed)

        def review(*units, text=source):
            return proof_clauses.check("a.example", path, text, list(units), calls, {})

        checked = review(start, end, pay, pause)
        self.assertEqual(checked.clauses, 5)
        self.assertEqual(checked.posts["a.example.pay"].declared, (5,))
        review(start, end, unit("kotoage", "pay", *entered, result, backed, result, backed), pause)
        for claims, message in [
                ([*entered, result], "contract invariant at each return"),
                ([*entered, result, backed, result], "contract invariant at each return"),
                ([*entered, backed, result], "contract invariant at each return"),
                ([result, backed], "precondition of end at each call"),
                ([first, second, result, backed], "precondition of end at each call"),
                ([first, second, first, result, backed], "precondition of end at each call"),
                ([second, first, second, first, result, backed], "precondition of end at each call"),
                ([dict(first, title="paid >= 0"), second, first, second, result, backed], "unmatched"),
                ([*entered, result, dict(backed, title="other: Held >= Owed")], "unmatched"),
                ([*entered, result, dict(backed, status="unknown")], "unmatched"),
                ([*entered, result, dict(backed, kind="loop-entry")], "unmatched")]:
            with self.subTest(claims=claims), self.assertRaisesRegex(ValueError, message):
                review(start, end, unit("kotoage", "pay", *claims), pause)
        with self.assertRaisesRegex(ValueError, "contract invariant at each return"):
            review(start, end, pay, unit("kotoage", "pause"))
        # The source decides which functions write. A report cannot relabel one.
        with self.assertRaisesRegex(ValueError, "contract invariant at each return"):
            review(start, end, pay, unit("view", "pause"))
        for missing in range(4):
            units = [start, end, pay, pause]
            if units.pop(missing) is end:
                continue
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "has no report"):
                review(*units)
        with self.assertRaisesRegex(ValueError, "missing source obligations"):
            review(start, pay, pause)
        for old, new in [("kotoage fn pause()", "kotoage fn pause() requires(Held >= 0)"),
                         ("view fn held()", "view fn held() requires(Held >= 0)"),
                         ("hajimari()", "hajimari() requires(true)"),
                         ("requires(paid >= 0)", "requires(paid >= 0, ExampleError::Negative)")]:
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, "preconditions"):
                proof_clauses.annotations(source.replace(old, new))

    def test_projection_separates_loop_and_contract_invariants(self):
        def split(source):
            return separate(permission_tokens(source), {"pay"})

        plain = "seiyaku Example { fn pay(int paid) { for i in range(3) { step(); } } }"
        source = """seiyaku Example {
  invariant backed((Held + 1) >= Owed);
  fn pay(int paid)
    requires(paid >= 0,)
  { for i in range(3) invariant((i + 1) <= 3 && i >= 0) { step(); } }
}"""
        code, clauses = split(source)
        self.assertEqual(code, permission_tokens(plain))
        for old, new in [("backed((Held + 1)", "backed((Held + 2)"), ("backed", "funded"),
                         ("(i + 1) <= 3", "(i + 1) <= 4"), ("paid >= 0", "paid >= 1")]:
            with self.subTest(new=new):
                changed, other = split(source.replace(old, new))
                self.assertEqual(changed, code)
                self.assertNotEqual(other, clauses)
        for old, new in [("Owed);", "Owed)"), ("invariant backed(", "invariant backed other("),
                         ("paid >= 0,", "paid >= 0, ExampleError::Negative")]:
            with self.subTest(new=new), self.assertRaises(ValueError):
                split(source.replace(old, new))

    def test_public_writer_needs_its_own_checked_postcondition(self):
        roots = {"a.pool.pay", "a.other.pay"}
        claim = {"kind": "ensures", "status": "proved"}
        public = {"name": "pay", "kind": "kotoage", "obligations": [claim]}
        proofs.require_asset_postconditions("a.pool", roots, [public])
        for unit in (dict(public, name="helper"), dict(public, kind="fn"),
                     dict(public, kind="bytecode"), dict(public, obligations=[]),
                     dict(public, obligations=[dict(claim, kind="prove")]),
                     dict(public, obligations=[dict(claim, status="unknown")])):
            with self.subTest(unit=unit), self.assertRaisesRegex(ValueError, "a.pool.pay"):
                proofs.require_asset_postconditions("a.pool", roots, [unit])

    def test_proof_projection_rejects_drift_and_preserves_payment_tokens(self):
        source = (ROOT / "contracts/cover/policy_manager.ko").read_text()
        words = reviewed_tokens(source)
        self.assertEqual(reviewed_tokens("// ensures(false)\n" + source), words)
        clause = "ensures(CoverSettledPayouts == old(CoverSettledPayouts) + result)"
        self.assertIn(clause, source)
        without = source.replace(clause, "", 1)
        for changed in (without, source.replace(clause, "ensures(true)", 1),
                        source.replace(clause, clause + " " + clause, 1),
                        without.replace("return payout;", clause + " return payout;", 1)):
            with self.assertRaises(ValueError):
                reviewed_tokens(changed)
        for before, after in (("amount: payout,", "amount: premium,"),
                              ("destination: CoverPolicyOwner.", "destination: OtherOwner.")):
            self.assertEqual(source.count(before), 1)
            self.assertNotEqual(reviewed_tokens(source.replace(before, after)), words)

    @staticmethod
    def export(*names):
        return "import Kotodama\n\nset_option maxRecDepth 100000\n" + "".join(
            f"\n/-! `{name}`\n\nassumptions [], goal 0 -/\n"
            f"\nnoncomputable def\n    {name}.obligation : Kotodama.Obligation := fixtureClaim\n"
            f"\nnoncomputable def {name}.certificate : Kotodama.Certificate := fixtureProof\n"
            f"\ntheorem {name} : Kotodama.Valid\n    {name}.obligation :=\n"
            f"  Kotodama.check_sound _ {name}.certificate\n    (by decide +kernel)\n"
            for name in names
        )

    def test_claims_match_actual_exports(self):
        # This checks the inventory only. Production independently requires
        # Lean acceptance of the definitions and certificates in the files.
        ordinary = {"status": "proved", "title": "claim", "id": "first", "kind": "ensures"}
        private = {"status": "proved", "title": "private `helper`: claim",
                   "id": "helper", "kind": "bytecode"}
        gap = {"status": "unknown", "title": "claim"}
        source = {"kind": "kotoage", "name": "pay", "obligations": [ordinary, ordinary]}
        comparison = {"kind": "bytecode", "name": "pay",
                      "obligations": [private, ordinary, gap, ordinary]}
        report = {"subject": {"name": "Example"}, "units": [source, comparison]}
        with tempfile.TemporaryDirectory() as path:
            directory = Path(path)
            first = directory / "Example_pay.lean"
            second = directory / "Example_pay_bytecode.lean"
            first.write_text(self.export("Example_pay_0", "Example_pay_1"))
            helper = "Example_pay_bytecode_private_helper_0_1"
            a, b, c = ("Example_pay_bytecode_" + i for i in ("0_1", "0_3", "2_1"))
            middle = a.removesuffix("_1") + "_2"
            annotations = (
                f"-- {a} uses {a} with p1 onwards = [FormulaId(11)]\n"
                f"-- {middle} uses {a} with p1 onwards = [FormulaId(12)]\n"
            )
            boundary = f"/-! `{b}`"
            original = self.export(helper, a, b, c).replace(boundary, annotations + boundary)
            for invalid in [
                self.export(helper, a, b, c),
                original.replace(f"{middle} uses {a}", f"{middle} uses {helper}"),
                original.replace(f"{middle} uses {a}", f"{middle} uses {b}"),
                original.replace("FormulaId(12)", "FormulaId(12), FormulaId(13)"),
                original.replace("FormulaId(12)", "unsupported"),
                original.replace(f"-- {middle} uses", f"-- {a} uses"),
                original.replace(f"theorem {b}", f"/-\ntheorem {b}") + "-/\n",
                original.replace(f"def {a}.certificate", f"def {b}.certificate"),
                self.export(a, b, c), self.export(helper, a, b), self.export(helper, b, a, c),
                self.export(helper, a, a, c), self.export(helper, b, c),
                self.export(helper, a, b, c.replace("_2_1", "_1_1")),
                original.replace("check_sound", "other"),
                original.replace(c + ".certificate", a + ".certificate"),
                original.replace("decide +kernel", "decide"),
                self.export(helper, a, b) + f"-- {c} uses {a} with p1 onwards = []\n",
            ]:
                second.write_text(invalid)
                with self.assertRaises(ValueError):
                    proofs.check_exports(report, directory)
            second.write_text(original)
            pins = proofs.check_exports(report, directory)
            policy = {f"{k}_obligations_sha256": v for k, v in pins.items()}
            proofs.check_obligations(first, pins, policy, bytecode=True)
            # These still have valid group names, consecutive theorem numbers
            # and arities. Only the ordered formula inventory changes.
            for rewritten in (
                original.replace("FormulaId(12)", "FormulaId(13)"),
                original.replace("goal 0", "goal 1", 1),
                original.replace("fixtureClaim", "differentClaim", 1),
                original + self.export(c.removesuffix("1") + "2").split("maxRecDepth 100000\n")[1],
            ):
                second.write_text(rewritten)
                actual = proofs.check_exports(report, directory)
                with self.assertRaisesRegex(ValueError, "bytecode_obligations_sha256"):
                    proofs.check_obligations(first, actual, policy, bytecode=True)
            second.write_text(original.replace("fixtureProof", "anotherProof"))
            self.assertEqual(proofs.check_exports(report, directory), pins)
            second.write_text(original)
            altered = copy.deepcopy(report)
            altered["units"][0]["obligations"][0]["title"] = "relabelled"
            with self.assertRaisesRegex(ValueError, "source_obligations_sha256"):
                proofs.check_obligations(first, proofs.check_exports(altered, directory), policy, bytecode=False)
            extra = directory / "extra.lean"
            extra.write_text(original)
            with self.assertRaises(ValueError):
                proofs.check_exports(report, directory)
            extra.unlink()
            first.write_text(self.export("Example_pay_0"))
            with self.assertRaises(ValueError):
                proofs.check_exports(report, directory)
            first.unlink()
            with self.assertRaises(ValueError):
                proofs.check_exports(report, directory)
            first.symlink_to(second)
            with self.assertRaises(ValueError):
                proofs.check_exports(report, directory)

    def test_farm_rejects_changed_accounting_and_payees(self):
        source = check_farm_ledger.FARM.read_text()
        model = check_farm_ledger.MODEL.read_text()
        check_farm_ledger.check(source, model)
        for old, new in (
            ("TotalStaked = TotalStaked + amount", "TotalStaked = TotalStaked - amount"),
            ("StakeOf[position] = staked - amount", "StakeOf[position] = amount - staked"),
            ("RewardBudget = RewardBudget - emitted", "RewardBudget = RewardBudget + emitted"),
            ("RewardBudget = RewardBudget + amount", "RewardBudget = RewardBudget + RewardRate"),
            ("RewardDistributed + reward", "RewardDistributed + accrued"),
            ("Accrued[position] = accrued - reward", "Accrued[position] = accrued + reward"),
            ("PositionClaimed[position] = PositionClaimed.get", "PositionClaimed[other] = PositionClaimed.get"),
            ("owner == staker", "owner != staker"),
            ("destination: staker,", "destination: context::authority(),"),
            ("CarryDebt[position] = carry_share(next_stake)", "CarryDebt[position] = 0"),
            ("accrue_position(position: position);", "if false { accrue_position(position: position); }"),
            ("require(staked >= amount,", "require(staked < amount,"),
            ("Accrued[position] = accrued - reward;", "return; Accrued[position] = accrued - reward;"),
            ("return 1_000_000_000;", "return 100_000;"),
        ):
            with self.subTest(expression=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    check_farm_ledger.check(source.replace(old, new), model)
        with self.assertRaises(ValueError):
            check_farm_ledger.check(source, model.replace("claimed + reward", "claimed - reward"))

    def test_farm_checks_reward_inputs_rounding_and_checkpoint_branches(self):
        source = check_farm_ledger.FARM.read_text()
        model = check_farm_ledger.MODEL.read_text()
        # Keep the extracted assignments and symbol counts intact. Change
        # only the indicated occurrence, including each pending credit alone.
        mutations = (
            ("hajimari(", "StakeAsset = stake_asset;", "StakeAsset = reward_asset;"),
            ("hajimari(", "RewardAsset = reward_asset;", "RewardAsset = stake_asset;"),
            ("hajimari(", "Treasury = treasury;", "Treasury = context::authority();"),
            ("hajimari(", "RewardRate = reward_rate;", "RewardRate = 0;"),
            ("hajimari(", "GlobalRewardIndex = 0;", "GlobalRewardIndex = 1;"),
            ("hajimari(", "RewardIndexRemainder = 0;", "RewardIndexRemainder = 1;"),
            ("hajimari(", "RewardIndexBasis = 0;", "RewardIndexBasis = 1;"),
            ("fn checked_quantity(", "require(false,", "require(true,"),
            ("fn position_reward(", "scale: 28", "scale: 27"),
            ("fn position_reward(", "Rounding::floor", "Rounding::ceil"),
            ("fn carry_share(", "Rounding::floor", "Rounding::ceil"),
            ("fn carry_share(", "value: RewardIndexBasis", "value: RewardIndexBasis + 1"),
            ("fn accrue_position(", "indexed + share - debt", "indexed + share + debt"),
            ("fn accrue_position(", "Rounding::floor", "Rounding::ceil"),
            ("if earned > 0", "+ pending;", "- pending;"),
            ("let pending = position_reward(", "+ pending;", "- pending;"),
            ("fn accrue_position(", "stake_amount == TotalStaked", "stake_amount != TotalStaked"),
            ("fn accrue_position(", "RewardIndexRemainder = 0;", "RewardIndexRemainder = 1;"),
            ("fn accrue_position(", "RewardIndexBasis = 0;", "RewardIndexBasis = 1;"),
            ("fn accrue_position(", "CarryDebt[position] = share;", "CarryDebt[position] = 0;"),
            ("fn sync_slot_impl(", "next_slot - CurrentSlot", "next_slot + CurrentSlot"),
            ("fn sync_slot_impl(", "emitted > RewardBudget", "emitted < RewardBudget"),
            ("fn sync_slot_impl(", "+ carry_share(TotalStaked)", "- carry_share(TotalStaked)"),
            ("fn sync_slot_impl(", "Rounding::toward_zero", "Rounding::ceil"),
            ("fn sync_slot_impl(", "RewardIndexBasis = TotalStaked;", "RewardIndexBasis = TotalStaked + 1;"),
            ("fn sync_slot_impl(", "GlobalRewardIndex + index_delta", "GlobalRewardIndex - index_delta"),
            ("fn sync_slot_impl(", "RewardBudget = RewardBudget - emitted;",
             "if false { RewardBudget = RewardBudget - emitted; }"),
            ("fn claim(", "RewardDebt[position] = GlobalRewardIndex;",
             "RewardDebt[position] = GlobalRewardIndex + 1;"),
        )
        for marker, old, new in mutations:
            with self.subTest(after=marker, expression=old):
                before, sep, after = source.partition(marker)
                self.assertTrue(sep)
                self.assertIn(old, after)
                with self.assertRaises(ValueError):
                    check_farm_ledger.check(before + sep + after.replace(old, new, 1), model)
        check_farm_ledger.check(source.replace("+ pending;", "+ /* credit */ pending;"), model)

    def test_n3x_projection_preserves_comparisons_operands_and_scale(self):
        source = check_n3x.HUB.read_text()
        model = check_n3x.MODEL.read_text()
        check_n3x.check(source, model)
        mutations = (
            ("10_000 * units", "9999 * units"),
            ("net_usdc);", "net_usdt);"),
            ("math::max(", "math::min("),
            ("math::abs(", "abs("),
            ("gap_after * total_before", "gap_after * total_after"),
            ("if total_before == 0", "if total_before == 1"),
            ("gap_after <=", "gap_after <"),
            ("10000000000000000000000000000,", "1,"),
            ("MAX_BASKET_TOTAL = 10_", "MAX_BASKET_TOTAL = 11_"),
            ("return true;", "return false;"),
        )
        for old, new in mutations:
            with self.subTest(expression=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    check_n3x.check(source.replace(old, new), model)

    def test_pool_projection_rejects_unmatched_supply_and_position_updates(self):
        source = check_bin_ledger.POOL.read_text()
        model = check_bin_ledger.MODEL.read_text()
        check_bin_ledger.check(source, model)
        mutations = (
            ("bin_share_supply_value(bin_id) + minted", "bin_share_supply_value(bin_id) - minted"),
            ("p.shares + minted", "p.shares + p.shares"),
            ("supply - shares;", "supply + shares;"),
            ("owned_shares - shares", "owned_shares - owned_shares"),
            ("p.bin == bin_id", "p.bin != bin_id"),
            ("recipient == p.owner", "recipient != p.owner"),
            ("p.debt_base = gb;", "p.shares = zero_quantity(); p.debt_base = gb;"),
            ("Positions[position_id] = p;", "Positions[position_id] = p; Positions.remove(position_id);"),
            ("BinShareSupply[bin_id] =", "if false { return zero_quantity(); } BinShareSupply[bin_id] ="),
            ("BinShareSupply[bin_id] =", "BinShareSupply[ActiveBin] ="),
            ("p.shares = p.shares + minted;", "if false { p.shares = p.shares + minted; }"),
        )
        for old, new in mutations:
            with self.subTest(expression=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    check_bin_ledger.check(source.replace(old, new), model)

    def test_pool_projection_checks_share_origins_and_owner_bindings(self):
        source = check_bin_ledger.POOL.read_text()
        model = check_bin_ledger.MODEL.read_text()
        # Keep the four arithmetic operations intact while changing the
        # meaning of their inputs, the selected position or the owner.
        mutations = (
            ("let quantity zero = 0;", "let quantity zero = 1;"),
            ("return BinShareSupply.get", "if bin_id == 1 { return zero_quantity(); } return BinShareSupply.get"),
            ("return p;", "return empty_position(p.owner, p.bin);"),
            ("var p = position;", "var p = empty_position(position.owner, position.bin);"),
            ("let minted = terms.0;", "let minted = terms.1;"),
            ("require(minted > zero_quantity()", "require(minted >= zero_quantity()"),
            ("return (minted, fb, fq);", "minted = zero_quantity(); return (minted, fb, fq);"),
            ("BinShareSupply[bin_id] = bin_share_supply_value(bin_id) + minted;",
             "let supply = zero_quantity(); BinShareSupply[bin_id] = supply + minted;"),
            ("let recipient = context::authority();", "let recipient = PoolOwner;"),
            ("provider: context::authority()", "provider: PoolOwner"),
            ("position_id != launchpad_position_id()", "position_id == launchpad_position_id()"),
            ("bin_id: InitializationBin", "bin_id: ActiveBin"),
            ("Positions[launchpad_position_id()] = empty_position(launchpad_executor, active_bin);",
             "if active_bin == 0 { Positions[launchpad_position_id()] = empty_position(launchpad_executor, active_bin); }"),
        )
        for old, new in mutations:
            with self.subTest(binding=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    check_bin_ledger.check(source.replace(old, new, 1), model)
        check_bin_ledger.check(source.replace("return p;", "return /* position */ p;"), model)
        with self.assertRaises(ValueError):
            check_bin_ledger.check(source, model.replace(":= owned + minted", ":= owned + 1"))

    def test_bundle(self):
        _, items = proofs.load_project(ROOT / "iroha.contracts.toml")
        snapshot = proofs.Snapshot.read(ROOT)
        policy = tomllib.loads(snapshot.policy.decode())
        proofs.contract_set(snapshot.sources, items, policy)
        with self.assertRaises(ValueError):
            proofs.contract_set(snapshot.sources, items[:-1], policy)
        policy["n3x.n3x_hub"]["units"].pop("burn_and_redeem")
        with self.assertRaises(ValueError):
            proofs.contract_set(snapshot.sources, items, policy)

    def test_replay_rejects_changed_sources_manifest_policy_and_file_set(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            contract = root / "contracts" / "sample.ko"
            inputs = (root / proofs.MANIFEST, root / proofs.POLICY, root / proofs.ASSET_ROOTS, contract)
            for path in inputs:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"initial")
            snapshot = proofs.Snapshot.read(root)
            snapshot.verify_current(root)
            for path in inputs:
                with self.subTest(changed=path.name):
                    path.write_bytes(b"changed")
                    with self.assertRaisesRegex(ValueError, path.name):
                        snapshot.verify_current(root)
                    path.write_bytes(b"initial")
            contract.unlink()
            with self.assertRaisesRegex(ValueError, "sample.ko"):
                snapshot.verify_current(root)
            contract.write_bytes(b"initial")
            contract.with_name("extra.ko").write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "extra.ko"):
                snapshot.verify_current(root)

    def test_all_permission_targets_and_controls_are_reviewed(self):
        snapshot = proofs.Snapshot.read(ROOT)
        policy = tomllib.loads(snapshot.policy.decode())
        _, items = proofs.load_project(ROOT / proofs.MANIFEST)
        for item in items:
            name = item["name"]
            source = snapshot.sources[item["source"]].decode()
            contract = policy[name]["seiyaku"]
            check = lambda text: proofs.check_permissions(name, contract, text)
            check(source + '// ledger::permission::grant()')
            with self.assertRaisesRegex(ValueError, "permission operation"):
                check(source + ' ledger :: permission :: grant(account: actor, permission: p);')
            changes = []
            initializations = []
            if name in proofs.TRIGGER_GRANTS:
                permission, target, handler = proofs.TRIGGER_GRANTS[name]
                changes += [(permission, "CanTransferAsset"), (target, "other_trigger"),
                            (f"trigger {target} -> {handler}", f"trigger {target} -> other_handler")]
                grant = source.index("ledger::permission::grant(", source.index("hajimari("))
                initializations.append(source[grant:source.index(";", grant) + 1])
            if name in {d.callee for d in proofs.DELEGATIONS.values()}:
                changes.append(("return context::seiyaku_subject();", "return context::authority();"))
            if name in proofs.DELEGATIONS:
                d = proofs.DELEGATIONS[name]
                assignment = f"{d.target} = {d.argument};"
                initializations += [f"{d.owner} = context::authority();", assignment]
                changes += [
                    ("Json transfer_permission,", "Json transfer_permission, AccountId recipient,"),
                    ("authorize(Admin)", "authorize(anyone)"),
                    (f"{d.owner} == context::authority()", "true"),
                    ("CanTransferAsset", "CanMintAssetToAccount"),
                    (d.callee.replace(".", "/") + ".to", "other.to"),
                    (f"address: {d.target}", "address: other"),
                    (assignment, f"{assignment} {d.target} = other;"),
                    (assignment, f"{d.argument} = other; {assignment}"),
                    (assignment, f"let {assignment}"),
                    ("if enabled {", "if !enabled {"),
                    ("account: grantee", "account: context::authority()"),
                    ("ledger::permission::revoke", "ledger::permission::grant"),
                ]
            for statement in initializations:
                with self.subTest(name=name, statement=statement):
                    self.assertIn(statement, source)
                    check(source.replace(statement, "/* if false { return; } */ " + statement))
                    for changed in (f"if false {{ {statement} }}", f"if true {{ return; }} {statement}"):
                        with self.assertRaisesRegex(ValueError, "bypassable permission initialization"):
                            check(source.replace(statement, changed))
            for before, after in changes:
                with self.subTest(name=name, mutation=after):
                    self.assertIn(before, source)
                    with self.assertRaises(ValueError):
                        check(source.replace(before, after))

    def test_direct_effect_inventory(self):
        example = '''
        // fn distract() { ledger::asset::mint(); }
        fn pay() {
            let name = "ledger::asset::burn(";
            ledger :: asset :: transfer(
                source: context::authority(), destination: vault, /* metadata */
                asset_definition: asset, amount: payable(q, 1),
            );
        }
        '''
        actual = proofs.effects(example)
        self.assertEqual(actual, {
            "pay": ["transfer(source:context::authority(),destination:vault,"
                    "asset_definition:asset,amount:payable(q,1))"]
        })
        self.assertNotEqual(actual, proofs.effects(example.replace("vault", "treasury")))
        with self.assertRaises(ValueError):
            proofs.effects(example.replace("transfer", "new_effect"))

    def test_precision_uses_the_reviewed_definition_and_full_scale(self):
        source = '''
        fn scale(AssetDefinitionId asset) -> int {
            let definition = ledger::query::asset_definition(asset).expect(E::Missing);
            return definition.numeric_scale.unwrap_or(28);
        }
        '''
        self.assertEqual(proofs.scale_reads(source), {"scale": "asset"})
        spaced = source.replace("::query::", " :: query /* lookup */ :: ").replace("(28)", "( 28 )")
        self.assertEqual(proofs.scale_reads(spaced), {"scale": "asset"})
        for changed in (source.replace("or(28)", "or(9)"), source.replace(".expect(E::Missing)", ""),
                        source.replace("definition.numeric", "other.numeric"),
                        source.replace("return definition", "let definition = other; return definition"),
                        source.replace("return definition", "return other_definition"),
                        source.replace("return definition", "ledger::query::asset_definition(x); return definition"),
                        source.replace("return definition", "return 28; // definition")):
            with self.assertRaises(ValueError):
                proofs.scale_reads(changed)
        snapshot = proofs.Snapshot.read(ROOT)
        policy = tomllib.loads(snapshot.policy.decode())
        _, items = proofs.load_project(ROOT / proofs.MANIFEST)
        policy["referral.registry"]["scale_reads"]["accrue"] = "other"
        with self.assertRaisesRegex(ValueError, "precision source"):
            proofs.contract_set(snapshot.sources, items, policy)

    def test_deployment_premise_follows_contract_invariants(self):
        path = Path("contracts/gate.ko")
        plain = b"seiyaku Gate { kotoage fn pay() { while true invariant(1 > 0) { } } }"
        shared = b"seiyaku Gate { invariant backed(1 > 0); kotoage fn pay() { } }"
        premise, other = proofs.DEPLOYED_ASSUMPTION, "network fees are applied outside"
        self.assertEqual(proofs.deployment(plain), [])
        self.assertEqual(proofs.deployment(shared), [premise])
        proofs.check_deployment({"assumptions": [other]}, path, plain)
        proofs.check_deployment({"assumptions": [premise, other]}, path, shared)
        upgraded = premise.replace("declares no kaizen", "has a kaizen")
        for source, assumptions in ((plain, [premise]), (shared, [other]), (shared, []),
                                    (shared, [premise, premise]), (shared, [upgraded])):
            with self.assertRaisesRegex(ValueError, "deployment assumption"):
                proofs.check_deployment({"assumptions": assumptions}, path, source)

    def test_queued_ledger_checks_mode_and_formula(self):
        path = Path("contracts/gate.ko")
        source = b"source"
        report = {
            "schema": "iroha.proof_report.v1",
            "subject": {"kind": "seiyaku", "name": "Gate", "source": path.as_posix(),
                        "source_hash": proofs.source_hash(source)},
            "assumptions": list(proofs.QUEUED_ASSUMPTIONS),
            "checkers": [{"name": "kotodama-kernel", "status": "checked"},
                         {"name": "lean", "version": "test", "status": "checked"}],
            "units": [{"name": "pay", "kind": "kotoage", "obligations": [
                {"id": "Gate::pay/ensures/0", "status": "proved", "kind": "ensures",
                 "title": "amount > 0", "certificate": {"digest": "0" * 64, "nodes": 1}}]}],
            "totals": dict(proved=1, unknown=0, unsupported=0, refuted=0),
        }
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            file = directory / "Gate_pay.lean"
            formula = self.export("Gate_pay_0")
            file.write_text(formula)
            policy = {"seiyaku": "Gate", "units": {"pay": 1},
                      "specification_sha256": proofs.specification_hash(report["units"]),
                      "queued_obligations_sha256": proofs.check_exports(report, directory)["source"]}

            def check(item):
                return proofs.check_queued(item, directory, path, policy, "test", source=source)

            self.assertEqual(check(report), 1)
            for assumptions in (None, [], report["assumptions"][:1],
                                report["assumptions"] + ["extra premise"], report["assumptions"] * 2):
                with self.assertRaisesRegex(ValueError, "queued ledger assumptions"):
                    check(dict(report, assumptions=assumptions))
            # A contract invariant adds the deployment premise. Nothing else may.
            premise = proofs.DEPLOYED_ASSUMPTION
            with self.assertRaisesRegex(ValueError, "queued ledger assumptions"):
                check(dict(report, assumptions=[premise, *report["assumptions"]]))
            skipped = copy.deepcopy(report)
            skipped["checkers"][1]["status"] = "not_run"
            with self.assertRaisesRegex(ValueError, "required checkers"):
                check(skipped)
            file.write_text(formula.replace("fixtureClaim", "onlyInitialBalances"))
            policy["source_obligations_sha256"] = proofs.check_exports(report, directory)["source"]
            with self.assertRaisesRegex(ValueError, "queued_obligations_sha256"):
                check(report)
            file.write_text(formula)
            del policy["queued_obligations_sha256"]
            with self.assertRaisesRegex(ValueError, "queued_obligations_sha256"):
                check(report)

    def test_results_are_nonempty_fresh_and_checked(self):
        policy = {"seiyaku": "Gate", "units": {"pay": 1}}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "gate.ko"
            pinned = b"source"
            path.write_bytes(pinned)
            original = {
                "schema": "iroha.proof_report.v1",
                "subject": {"kind": "seiyaku", "name": "Gate", "source": path.as_posix(),
                            "source_hash": proofs.source_hash(path.read_bytes())},
                "checkers": [{"name": "kotodama-kernel", "status": "checked"},
                             {"name": "lean", "version": "test", "status": "checked"}],
                "units": [{"name": "pay", "kind": "fn", "obligations": [
                    {"id": "Gate::pay/ensures/0", "status": "proved",
                     "kind": "ensures", "title": "amount > 0",
                     "certificate": {"digest": "b" * 64, "nodes": 1}}]}],
                "totals": dict(proved=1, unknown=0, unsupported=0, refuted=0),
            }

            policy["specification_sha256"] = proofs.specification_hash(original["units"])

            def check(report):
                return proofs.check_report(report, path, policy, "test", source=pinned)

            self.assertEqual(check(original), 1)
            for mutate in (
                lambda report: report["units"].clear(),
                lambda report: report["units"][0]["obligations"].clear(),
                lambda report: report["units"][0]["obligations"][0].pop("certificate"),
                lambda report: report["units"][0]["obligations"][0].update(title="true"),
                lambda report: report["units"][0]["obligations"][0].update(status="unknown"),
                lambda report: report["checkers"][1].update(status="not_run"),
                lambda report: report["checkers"][1].update(version="wrong"),
                lambda report: report["totals"].update(unsupported=1),
            ):
                bad = copy.deepcopy(original)
                mutate(bad)
                with self.assertRaises(ValueError):
                    check(bad)
            path.write_bytes(b"changed")
            # A fresh report for the edited file does not prove the revision
            # on which the direct-write inventory was checked.
            original["subject"]["source_hash"] = proofs.source_hash(path.read_bytes())
            with self.assertRaises(ValueError):
                check(original)

    def test_import_coverage_includes_views_without_double_counting(self):
        dependencies = {
            "router.swap": {"pool.swap", "oracle.price"},
            "router.quote": {"oracle.price"},
            "pool.swap": {"oracle.price"},
            "oracle.price": set(),
            "other.deposit": set(),
        }
        roots = {"router.swap", "pool.swap", "other.deposit"}
        self.assertEqual(proofs.import_gaps(roots, dependencies, set()), {})
        self.assertEqual(proofs.import_gaps(roots, dependencies, {"oracle.price"}), {
            "router.swap": {"oracle.price"}, "pool.swap": {"oracle.price"},
        })
        # A local failure is counted only locally. Two open callees count
        # against a single locally successful caller only once.
        pending = {"pool.swap", "oracle.price", "other.deposit"}
        self.assertEqual(proofs.import_gaps(roots, dependencies, pending),
                         {"router.swap": {"pool.swap", "oracle.price"}})
        for inventory, graph, missing in (
            (roots | {"unknown"}, dependencies, pending),
            (roots, dependencies, {"unknown"}),
            (roots, dict(dependencies, broken={"unknown"}), pending),
        ):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "unaccounted"):
                proofs.import_gaps(inventory, graph, missing)

    def test_private_and_public_comparisons_require_all_state_and_effects(self):
        required, helpers = proofs.comparison_inventory(b"""
            state StateMap<int, quantity> Zed;
            state AccountId Owner;
            // state int Ignored;
            fn totals(int x) -> (int, int) { return (x,x); }
            view fn caller() authorize(anyone) -> int { return 0; }
        """)
        self.assertEqual(helpers, {"totals"})
        self.assertEqual(required[4:-1], [
            "`Owner` is left as the source leaves it",
            "`Zed` is left as the source leaves it",
        ])
        def complete(items):
            return proofs.complete_comparison(items, required, helpers)
        child = [f"private `totals`: {t}" for t in required]
        both = child + required
        self.assertTrue(complete(["each arithmetic branch decision follows from its premise",
                                  "every number the bytecode uses as a machine word is enumerated",
                                  *required]))
        self.assertTrue(complete(both))
        for i in range(len(both)):
            with self.subTest(removed=both[i]):
                self.assertFalse(complete(both[:i] + both[i+1:]))
        for bad in (child, child * 2 + required, required * 2, [None] + required,
                    [t.replace("`totals`", "`caller`") for t in both]):
            self.assertFalse(complete(bad))

    def test_bytecode_requires_every_public_declaration_and_certificate(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "gate.ko"
            path.write_text("seiyaku Gate {\n hajimari() {}\n kotoage fn pay() authorize(Entry) {}\n"
                            " // view fn comment()\n view fn read() authorize(anyone) -> int { return 0; }\n}")
            def unit(name, kind):
                titles = (proofs.comparison_inventory(path.read_bytes())[0]
                          if kind == "bytecode" else ["positive"])
                return {"name": name, "kind": kind, "obligations": [
                    {"id": f"Gate::{name}/{kind}/{i}", "status": "proved",
                     "kind": kind, "title": title,
                     "certificate": {"digest": "b" * 64, "nodes": 2}}
                    for i, title in enumerate(titles)]}
            source = unit("pay", "ensures")
            policy = {"seiyaku": "Gate", "units": {"pay": 1},
                      "specification_sha256": proofs.specification_hash([source])}
            report = {
                "schema": "iroha.proof_report.v1",
                "subject": {"kind": "seiyaku", "name": "Gate", "source": path.as_posix(),
                            "source_hash": proofs.source_hash(path.read_bytes())},
                "checkers": [{"name": "kotodama-kernel", "status": "checked"},
                             {"name": "lean", "version": "test", "status": "checked"},
                             {"name": "ivm-bytecode", "status": "checked",
                              "functions": {"total": 3, "validated": 3}}],
                "units": [source, *(unit(n, "bytecode") for n in ("hajimari", "pay", "read"))],
                "totals": dict(proved=16, unknown=0, refuted=0, unsupported=0),
            }
            pinned = path.read_bytes()
            def check():
                return proofs.check_report(report, path, policy, "test", source=pinned, bytecode=True)
            self.assertEqual(check(), 16)
            path.write_text("view fn added() {}")
            # The bytecode declaration inventory must use the same pinned input.
            self.assertEqual(check(), 16)
            last = report["units"].pop()
            with self.assertRaises(ValueError):
                check()
            report["units"].append(last)
            # A matching public count and plausible total cannot stand in for a missing effect.
            effect = last["obligations"].pop()
            report["totals"]["proved"] -= 1
            with self.assertRaisesRegex(ValueError, "incomplete bytecode aspects"):
                check()
            last["obligations"].append(effect)
            report["totals"]["proved"] += 1
            last["obligations"] = last["obligations"][:1]
            last["obligations"][0]["status"] = "unsupported"
            with self.assertRaises(ValueError):
                check()
            report["checkers"][-1].update(status="partial", functions=dict(total=3, validated=2))
            self.assertEqual(proofs.bytecode_coverage(report, path, policy, pinned), (2, ["read"]))
            with self.assertRaises(ValueError):
                check()
            claim = last["obligations"][0]
            claim["certificate"] = None
            report["totals"].update(proved=11, unsupported=1)

            def inspect():
                return proofs.inspect_replay(report, path, policy, "test", source=pinned, bytecode=True)

            self.assertEqual(inspect(), proofs.Replay(1, 10, 2, ("read",), 1, 0, 0))
            with self.assertRaisesRegex(ValueError, "incomplete bytecode"):
                check()
            # Unsupported comparisons must never mask a missing proof elsewhere.
            for item, field, value in [
                (report["checkers"][1], "status", "failed"),
                (report["totals"], "proved", 4),
                (source["obligations"][0], "certificate", None),
                (report["units"][1]["obligations"][0], "certificate", None),
                (claim, "id", source["obligations"][0]["id"]),
                (claim, "status", "refuted"),
                (claim, "status", "unknown"),
            ]:
                old = item[field]
                item[field] = value
                with self.assertRaises(ValueError):
                    inspect()
                item[field] = old
            for status in ("unknown", "refuted"):
                claim["status"] = status
                report["totals"] = dict(proved=11, unsupported=0, unknown=0, refuted=0)
                report["totals"][status] = 1
                self.assertEqual(inspect().missing, ("read",))
                self.assertEqual(getattr(inspect(), status), 1)
                with self.assertRaisesRegex(ValueError, "incomplete bytecode"):
                    check()
