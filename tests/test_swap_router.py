"""Review router and launchpad imports and exercise the connected pool and ledger models."""
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_executor_postconditions as executor
import check_swap_router as proof
import check_router_postconditions as post
import check_pool_postconditions as linked
import pool_balance_clauses as pool


class PoolImports(unittest.TestCase):
    def fixture(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        override = patch.object(pool, "artifact", lambda path: Path(temp.name) / (path.stem + ".to"))
        override.start()
        self.addCleanup(override.stop)
        bindings = {}
        for path, name in pool.CALLEES.items():
            file = pool.artifact(path)
            file.write_bytes(name.encode())
            digest = pool.source_hash(b"iroha:ivm:contract-artifact:v1\0" + file.read_bytes())
            manifest = {"code_hash": f"hash:{digest.upper()}#1234", "seiyaku_name": name}
            file.with_suffix(".manifest.json").write_text(json.dumps(manifest))
            bindings[path] = (f"calls enter `{name}` only as the artifact {digest} "
                              "that its proved source compiles to; host assumptions")
        return pool.Inputs.read(), bindings

    def test_both_chains_share_inputs(self):
        captured = []
        original, _ = self.fixture()
        with patch.object(linked.pool.Inputs, "read", return_value=original) as read:
            def collect(_koto, _checker, inputs):
                captured.append(inputs)

            with patch.object(linked, "verify", collect), patch.object(post, "verify", collect), \
                    patch.object(executor, "verify", collect), patch.object(linked.factory, "verify", collect), \
                    patch.object(linked.tick, "verify", collect):
                linked.check_all(Path("koto"), Path("checker"))
        read.assert_called_once_with()
        self.assertEqual(len(captured), 5)
        self.assertTrue(all(item is original for item in captured))
        inputs = original.files()
        for path in pool.CALLEES:
            inputs[path] = b"changed"
            self.assertNotEqual(original.files()[path], b"changed")
        for path in original.compiled:
            with self.subTest(path=path), self.assertRaises(ValueError):
                replace(original, compiled={**original.compiled, path: b"changed"}).verify_current()

    def test_portable_claims_and_lean_equations_are_reviewed_together(self):
        source = linked.MODEL.read_text()
        linked.check_model(source)
        for old, new in (("large - high", "high - large"), ("d + low ≤ 0", "d + low < 0"),
                         ("d + (x + y) = 0", "d + (x - y) = 0"),
                         ("+ r.row outer.dst outer.second y", "- r.row outer.dst outer.second y"),
                         ("+ r.row outer.src outer.second y -", "- r.row outer.src outer.second y -"),
                         (".transfer pool.dst pool.src w", ".transfer pool.src pool.dst w"),
                         ("x + y + x + y", "x + y + x - y"),
                         ("totalOut + output", "totalOut - output"),
                         ("+ r.row c.actor c.inventory top", "- r.row c.actor c.inventory top"),
                         ("leg c.payment c.factory c.treasury", "leg c.payment c.treasury c.factory")):
            with self.subTest(term=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    linked.check_model(source.replace(old, new))
        for policy in (post.POLICY, executor.POLICY):
            with patch.dict(policy, specification_sha256="0" * 64), self.assertRaises(ValueError):
                linked.check_model(source)

    def test_imported_pool_adds_only_portable_row_constraints(self):
        snapshot = linked.Snapshot.read(ROOT)
        original = snapshot.sources[ROOT / pool.POOL].decode()
        extended = pool.proof_source(snapshot).decode()
        pool.check_program(original, extended)
        self.assertEqual(extended.count("ensures("), original.count("ensures(") + 15)
        for name in (*pool.SWAPS, pool.SEED):
            header = extended.split(f"fn {name}(", 1)[1].split("{", 1)[0]
            extra = header.split("ensures(")[-1 if name == pool.SEED else -7:]
            for clause in extra:
                self.assertIn("forall(AccountId who, AssetDefinitionId coin:", clause)
                self.assertIn(pool.DELTA, clause)
                for hidden in ("BaseAsset", "QuoteAsset", "VaultAccount", "authority()"):
                    self.assertNotIn(hidden, clause)
        for original_text, changed in (
            ("amount_in >= result ? amount_in : result", "amount_in >= result ? result : amount_in"),
            ("+ (amount_in + min_out) == 0", "+ (amount_in - min_out) == 0"),
            ("require_full_fill: 1", "require_full_fill: 0"),
            ("coin == QuoteAsset ? result : 0", "coin == BaseAsset ? result : 0"),
        ):
            with self.subTest(clause=original_text):
                self.assertIn(original_text, extended)
                with self.assertRaises(ValueError):
                    pool.check_program(original, extended.replace(original_text, changed, 1))

    def test_router_reverses_only_the_two_outer_legs(self):
        source = proof.ROUTER.read_text()
        extended = post.annotated(source)
        for name, incoming, outgoing in (
            ("route_swap", post.SELECT, "input_is_base == 1 ? QuoteAsset : BaseAsset"),
            ("route_exact_in_base", "BaseAsset", "QuoteAsset"),
            ("route_exact_in_quote", "QuoteAsset", "BaseAsset"),
        ):
            header = extended.split(f"fn {name}(", 1)[1].split("{", 1)[0]
            cases = header.split("forall(AccountId who, AssetDefinitionId coin:")[1:]
            self.assertEqual(len(cases), 8)
            self.assertIn(pool.bounded(pool.DELTA, "amount_in", "result"), cases[-1])
            expected = (
                f"{pool.DELTA} + (who == context::authority() && coin == ({incoming}) ? amount_in : 0)"
                f" - (who == RouterContractAccount && coin == ({incoming}) ? amount_in : 0)"
                f" + (who == RouterContractAccount && coin == ({outgoing}) ? result : 0)"
                f" - (who == context::authority() && coin == ({outgoing}) ? result : 0)"
            )
            for claim in cases[:-1]:
                self.assertEqual(claim.count(expected), 2)
                self.assertNotIn("implies(", claim)
            with self.assertRaises(ValueError):
                post.check_program(source, extended.replace(expected, pool.DELTA, 1))

    def test_router_import_has_exact_additions(self):
        source = proof.ROUTER.read_text()
        extended = post.annotated(source)
        post.check_program(source, extended)
        self.assertEqual(extended.count("ensures(result >= min_out)"), 3)
        helper = extended.split("fn route_swap_impl(", 1)[1].split("kotoage fn", 1)[0]
        self.assertNotIn("ensures(", helper)
        self.assertEqual(helper.count("prove("), 4)
        for changed in (extended.replace("amount_in: amount_in", "amount_in: min_out", 1),
                        extended.replace("result >= min_out", "result >= 0", 1),
                        extended.replace("BaseAsset : QuoteAsset", "QuoteAsset : BaseAsset", 1)):
            with self.assertRaises(ValueError):
                post.check_program(source, changed)

    def test_executor_import_retains_public_claims_and_needs_no_funding_guard(self):
        source = (ROOT / executor.EXECUTOR).read_text()
        extended = executor.annotated(source)
        executor.check_program(source, extended)
        self.assertEqual(extended.count("ensures("), 5)
        self.assertNotIn("implies(", extended)
        self.assertNotIn("BaseAsset != QuoteAsset", extended)
        self.assertNotIn("ensures(", extended.split("kotoage fn seed_liquidity(", 1)[0])
        for original, changed in (
            ("amount_in: amount_in", "amount_in: min_out"),
            ("ensures(result > 0)", "ensures(result >= 0)"),
            ("old(SaleFactoryContractAccount)", "old(ExecutorContractAccount)"),
            ("amount_in + min_out + amount_in + min_out", "amount_in + min_out"),
            ("(BaseAsset) ? amount_in", "(QuoteAsset) ? amount_in"),
            ("(QuoteAsset) ? min_out", "(QuoteAsset) ? amount_in"),
            ("who == ExecutorContractAccount", "who == SaleFactoryContractAccount"),
            ("+ (amount_in + min_out) == 0", "+ (amount_in - min_out) == 0"),
            ("total_supply(asset_definition: coin)", "total_supply(asset_definition: QuoteAsset)"),
        ):
            with self.subTest(original=original):
                self.assertIn(original, extended)
                with self.assertRaises(ValueError):
                    executor.check_program(source, extended.replace(original, changed, 1))

    def test_opaque_router_loses_every_imported_claim_on_each_return(self):
        extended = post.annotated(proof.ROUTER.read_text())
        body = extended.split("fn route_swap_impl(", 1)[1].split("kotoage fn", 1)[0]
        points = [" ".join(part.split(");", 1)[0].split()) for part in body.split("prove(")[1:]]
        report = {"assumptions": [pool.QUEUED_RULE], "units": []}
        for fn, checks, paths in ((post.HELPER, points, 0), ("route_swap", points, 2),
                                 ("route_exact_in_base", points[:2], 1),
                                 ("route_exact_in_quote", points[2:], 1)):
            header = extended.split(f"fn {fn}(", 1)[1].split("{", 1)[0]
            claims = [("prove", title) for title in checks]
            claims += [("ensures", " ".join(clause.strip()[:-1].split()))
                       for clause in header.split("ensures(")[1:]] * paths
            results = []
            for i, (kind, title) in enumerate(claims):
                hidden = kind == "ensures" and (title == "result >= min_out" or "ledger::asset::" in title)
                results.append({"id": f"DlmmRouter::{fn}/{kind}/{i}", "kind": kind, "title": title,
                                "status": "unknown" if hidden else "proved"})
            report["units"].append({"name": fn, "kind": "kotoage" if paths else "fn",
                                    "obligations": results})
        post.check_opaque(report)
        with self.assertRaises(ValueError):
            post.check_opaque(dict(report, assumptions=["calls enter `DlmmPool`"]))
        for unit in report["units"][1:]:
            for result in unit["obligations"]:
                if result["status"] == "unknown":
                    with self.subTest(claim=result["id"]):
                        result["status"] = "proved"
                        with self.assertRaises(ValueError):
                            post.check_opaque(report)
                        result["status"] = "unknown"

    def test_opaque_executor_loses_only_linked_claims(self):
        extended = executor.annotated((ROOT / executor.EXECUTOR).read_text())
        header = extended.split("kotoage fn seed_liquidity(", 1)[1].split("{", 1)[0]
        titles = [" ".join(clause.strip()[:-1].split()) for clause in header.split("ensures(")[1:]]
        claims = [{"id": f"LaunchpadLiquidityExecutor::seed_liquidity/ensures/{i}",
                   "kind": "ensures", "title": title, "status": "unknown" if i >= 2 else "proved"}
                  for i, title in enumerate(titles)]
        unit = {"name": "seed_liquidity", "kind": "kotoage", "obligations": claims}
        report = {"units": [unit], "assumptions": [pool.QUEUED_RULE]}
        executor.check_opaque(report)
        for index, status in ((0, "unknown"), (1, "unknown"), (2, "proved"),
                              (3, "proved"), (4, "proved"), (2, "unsupported"), (3, "unsupported")):
            with self.subTest(index=index, status=status):
                old = claims[index]["status"]
                claims[index]["status"] = status
                with self.assertRaises(ValueError):
                    executor.check_opaque(report)
                claims[index]["status"] = old
        with self.assertRaises(ValueError):
            executor.check_opaque(dict(report, assumptions=["calls enter `DlmmPool`"]))
        claims[-1]["title"] = "result > 0"
        with self.assertRaises(ValueError):
            executor.check_opaque(report)

    def test_ordered_artifact_bindings_and_entry_rule(self):
        inputs, bindings = self.fixture()
        leaf = bindings[pool.POOL]
        for path in (pool.ROUTER, pool.EXECUTOR):
            caller = bindings[path]
            names = (pool.POOL, path)
            expected = [pool.QUEUED_RULE, leaf, caller]
            report = {"assumptions": expected}
            inputs.check_bindings(report, *names)
            for wrong in ([leaf, caller], [pool.QUEUED_RULE] + expected, expected[:-1],
                          expected + [caller], [pool.QUEUED_RULE, caller, leaf],
                          [pool.QUEUED_RULE, leaf, caller.replace("artifact ", "artifact 0")]):
                with self.assertRaises(ValueError):
                    inputs.check_bindings({"assumptions": wrong}, *names)
            for name in names:
                file = pool.artifact(name)
                for key in (file, file.with_suffix(".manifest.json")):
                    broken = replace(inputs, compiled={**inputs.compiled, key: b"changed"})
                    with self.assertRaises(ValueError):
                        broken.check_bindings(report, *names)


class SwapRouter(unittest.TestCase):
    def test_router_projection(self):
        source, model = proof.ROUTER.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ("dlmm_pool.to", "dlmm_router.to"),
            ("quantity amount_in, int input_is_base, quantity min_out",
             "quantity min_out, int input_is_base, quantity amount_in"),
            ("require_full_fill: true", "require_full_fill: false"),
            ("input_is_base: 1, min_out: min_out", "input_is_base: 0, min_out: min_out"),
            ("RouterContractAccount = context::seiyaku_subject()", "RouterContractAccount = guardian"),
            ("BaseAsset = base_asset", "BaseAsset = quote_asset"),
            ("direction == 1 ? BaseAsset", "direction == 0 ? BaseAsset"),
            ("return (\n            BaseAsset,", "return (\n            QuoteAsset,"),
            ("if input_is_base == 1 {", "if input_is_base == 0 {"),
            ("destination: RouterContractAccount,", "destination: trader,"),
            ("source: RouterContractAccount,", "source: trader,"),
            ("swap_exact_in_base(", "swap_exact_in_quote("),
            ("swap_exact_in_quote(", "swap_exact_in_base("),
            ("amount: amount_out,", "amount: min_out,"),
            ("SwapHistoryMinOut[record_id] = min_out", "SwapHistoryMinOut[record_id] = amount_out"),
            ("return amount_out;", "return min_out;"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)

    def test_transfer_endpoints_and_order(self):
        source, model = proof.ROUTER.read_text(), proof.MODEL.read_text()
        for old, new in (
            ("user router q", "router user q"),
            ("router vault q", "router vault paid"),
            ("vault router paid", "vault user paid"),
            ("router user paid", "router vault paid"),
        ):
            with self.subTest(old=old), self.assertRaises(ValueError):
                proof.check(source, model.replace(old, new, 1))

    def test_alternating_directions(self):
        # One bin at physical key +1, step 100. Its directed key changes sign
        # on every swap. The account order is vault, router, custody.
        program = """
import SoraSwap.TwammPool
open SoraSwap
def initial : SwapFees.Inventory := fun k _ =>
  if k = 1 then ⟨1000000,0,0,1000000,[⟨1000000,0,0⟩]⟩ else BinLedger.empty
def ledger : Ledger.State 3 :=
  ⟨fun _ => .unlimited,fun _ => 2000007,fun _ i => if i = 1 then 7 else 1000000⟩
def pool (d : Bool) (s : SwapFees.Inventory) : SwapExecution.Pool :=
  let key := BinCache.orient d 1
  let read := fun k =>
    let r := s (BinCache.orient d k)
    (⟨BinPrice.factor 100,by decide,(r true).reserve,(r false).reserve⟩ : SwapArithmetic.Snapshot)
  ⟨⟨d,none,none,0,0,0,10000,by decide⟩, read, [key],key,
   fun k => if k = BinIndex.first then key else BinIndex.last,
   BinPrice.factor 100,by decide,0,64,by decide⟩
def trades (s : SwapFees.Inventory) (l : Ledger.State 3) :
    List (Bool × Nat) → Option (List (List Nat))
  | [] => some []
  | (d,q) :: xs => do
    let p := pool d s
    let (used,paid) ← SwapExecution.execute p q 0 true
    let _ ← SwapExecution.execute p q paid true
    if (SwapExecution.execute p q (paid + 1) true).isSome then none else
      let (src,dst) := if d then (0,1) else (1,0)
      let ops := Flows.route src dst 2 1 0 used paid
      let l' ← Ledger.run (fun _ _ => true) l ops
      -- Materialize this bin before the next snapshot to avoid recomputing old plans.
      let written := SwapHistory.updated p q s
      let base := written 1 true
      let quote := written 1 false
      let t : SwapFees.Inventory := fun k side =>
        if k = 1 then (if side then base else quote) else BinLedger.empty
      let positions := [true,false].flatMap fun side =>
        let b := t 1 side
        [b.reserve,b.pot,b.growth,b.total]
      let balances := [0,1].flatMap fun asset => [0,1,2].map (l'.balance asset)
      let record := [used,paid,SwapExecution.deposits p q,SwapExecution.fees p q]
      return (record ++ positions ++ balances) :: (← trades t l' xs)
"""
        cases = [(i % 2 == 0, q) for i, q in enumerate([11001, 40011, 2, 100, 21119, 30425] * 3)]
        args = ",".join(f"({str(d).lower()},{q})" for d, q in cases)
        program += f"#eval (trades initial ledger [{args}]).getD []\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        expected = []
        reserves = [10**6, 10**6]
        pots = [0, 0]
        balances = [[10**6, 7, 10**6] for _ in range(2)]
        for d, q in cases:
            src, dst = (0, 1) if d else (1, 0)
            net = 99 * q // 100
            paid = net * 10001 // 10000 if d else net * 10000 // 10001
            reserves[src] += net
            pots[src] += q - net
            reserves[dst] -= paid
            balances[src][0] += q
            balances[src][2] -= q
            balances[dst][0] -= paid
            balances[dst][2] += paid
            row = [q, paid, net, q - net]
            for side in range(2):
                row.extend([reserves[side], pots[side], pots[side] * 10**22, 10**6])
            expected.append(row + balances[0] + balances[1])
        self.assertEqual(json.loads(result.stdout), expected)


if __name__ == "__main__":
    unittest.main()
