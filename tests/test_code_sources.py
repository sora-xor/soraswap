# SPDX-License-Identifier: Apache-2.0
"""Synthetic source-to-write certificates, independent of the compiled artifacts."""
from dataclasses import replace
from pathlib import Path
from struct import pack
from unittest.mock import patch
import unittest

from lean_test_support import build_lean_modules
from test_code_header import artifact, _header
from test_code_binding import BLOB, PATH, SCHEMA, _file, _frame, _pointer
from test_code_carry import LOADS
from test_code_flow import CALL, RET, ROUTER, TRANSFER
from test_code_publish import TRANSFER as PUBLICATION

import check_code_flow as flow
import check_code_targets as targets
import check_code_sources as sources
from check_asset_access import check_bundle
from verify_contract_proofs import Images, Snapshot

ROOT = Path(__file__).resolve().parents[1]
EXECUTOR = "launchpad.liquidity_executor"
SITE = sources.Site("move_seed", 0, 508, 44, 6)
SELECT = (0x20070000, 0x200A1800, 0x200B1700, 0x200C0900, 0x200D0800, 0x200E0700)


def _helper(entry="seed_liquidity", selection=SELECT):
    # Keep the reviewed PC while replacing unrelated code with returns.
    words = (RET,) * 482 + LOADS + selection + PUBLICATION + (TRANSFER, RET)
    return artifact(pack(f"<{len(words)}I", *words), entry, 482 * 4)


def _images(raw):
    return Images({EXECUTOR: {"artifact_hex": raw.hex()}}, {EXECUTOR: []})


def _edit(snapshot, writer, old, new):
    route = writer == "route_swap_impl"
    file = ROOT / "contracts" / ("dlmm/dlmm_router.ko" if route else "n3x/n3x_hub.ko")
    raw = snapshot.sources[file]
    start = raw.index(old.encode(), raw.index(f"fn {writer}(".encode()))
    edited = raw[:start] + new.encode() + raw[start+len(old):]
    return replace(snapshot, sources={**snapshot.sources, file: edited})


def _check(lines):
    prelude = ["import SoraSwap.CodeSwap", "open SoraSwap SoraSwap.CodeImage",
               "set_option Elab.async false", "set_option maxRecDepth 16384",
               "set_option maxHeartbeats 8000000"]
    check_bundle("\n".join(prelude + lines), ROOT / "formal")


class CodeSourcesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeInventory", "SoraSwap.CodeBasketTable",
                           "SoraSwap.CodeRouteBundle", "SoraSwap.CodeBinImage",
                           "SoraSwap.CodePoolBundle")

    def test_catalog_and_span_failures(self):
        book = sources.catalog()
        self.assertEqual(book[EXECUTOR], [SITE])
        self.assertEqual(sum(map(len, book.values())), 42)
        self.assertEqual(len({(k, s.pc) for k, v in book.items() for s in v}), 42)
        self.assertEqual(len({(k, s.method, s.ordinal) for k, v in book.items() for s in v}), 42)
        with patch.object(Path, "read_text", return_value='  ⟨"x.y","main",0,42,.unknown,4,'):
            with self.assertRaisesRegex(ValueError, "unknown direct operation"):
                sources.catalog()
        raw = _helper()
        with self.assertRaisesRegex(ValueError, "missing compiled owner"):
            sources.entries(_images(raw))
        for sites in [[], [SITE, SITE], [replace(SITE, code=34)], [replace(SITE, pc=507)]]:
            with self.subTest(sites=sites), self.assertRaisesRegex(ValueError, "physical instructions"):
                sources.witnesses(EXECUTOR, raw, sites, 0)
        with self.assertRaisesRegex(ValueError, "selection span"):
            sources.witnesses(EXECUTOR, raw, [replace(SITE, count=32)], 0)
        with self.assertRaisesRegex(ValueError, "missing helper argument loads"):
            sources.helpers(_images(artifact(pack("<I", RET))))

    def test_authority_aliases(self):
        snapshot = Snapshot.read(ROOT)
        sources.source_aliases(snapshot)
        for writer, alias in [("deposit_and_mint", "user"), ("burn_and_redeem", "user"),
                              ("route_swap_impl", "trader")]:
            binding = f"let {alias} = context::authority();"
            # Comments, including code-like text, cannot supply or change a binding.
            sources.source_aliases(_edit(snapshot, writer, binding,
                                        f"let /* {alias} = other; */ {alias} = context :: authority ( );"))
            for changed in [
                f"/* {binding} */ let {alias} = other;",
                f"read({alias}); {binding}",
                binding + f" if flag {{ let {alias} = other; }}",
                binding + f" {alias} = other;",
                f"var {alias} = context::authority();",
            ]:
                with self.subTest(writer=writer, changed=changed), self.assertRaises(ValueError):
                    sources.source_aliases(_edit(snapshot, writer, binding, changed))

    def test_router_source_result(self):
        snapshot = Snapshot.read(ROOT)
        for old, new in [
            ("swap_exact_in_base(", "swap_exact_in_quote("),
            ("swap_exact_in_quote(", "swap_exact_in_base("),
            ("let amount_out =", "let ignored ="),
            ("amount: amount_out,", "amount: min_out,"),
            ("return amount_out;", "return amount_in;"),
        ]:
            with self.subTest(change=new), self.assertRaisesRegex(ValueError, "pool result"):
                sources.source_aliases(_edit(snapshot, "route_swap_impl", old, new))

    def test_stack_sensitive_write_paths(self):
        # Calls 0 -> 3 and 3 -> 5 save PCs 1 and 4. The inner write
        # occurs with both returns pending. The outer write needs both.
        words = [0x46010003, TRANSFER, RET, 0x46010002, RET, TRANSFER, RET]
        blocked = [*words[:-1], 0x60000004]  # abort instead of returning
        paths = {1: [3, 5, 6, 4, 1], 5: [3, 5]}
        for code in (words, blocked):
            edges = [flow.outgoing(i, word) for i, word in enumerate(code)]
            targets_by_pc = {pc: pc for pc in paths}
            if code == words:
                self.assertEqual(sources.balanced(edges, code, targets_by_pc, 0), paths)
            else:
                with self.assertRaisesRegex(ValueError, "stack"):
                    sources.balanced(edges, code, targets_by_pc, 0)

        lines = []
        for name, code in [("nested", words), ("aborted", blocked)]:
            raw = pack(f"<{len(code)}I", *code)
            lines.append(f"def {name} : CodeFlow.Text := ⟨{len(code)},0x{raw[::-1].hex()}⟩")
        lines.extend([
            f"example : CodeSteps.walk nested 1 0 [] {paths[1]} = true := by decide +kernel",
            f"example : CodeSteps.walk nested 5 0 [] {paths[5]} = true := by decide +kernel",
            "example : CodeSteps.walk nested 1 0 [] [1] = false := by decide +kernel",
            "example : CodeSteps.walk nested 1 0 [] [3,5,6,1] = false := by decide +kernel",
            "example : CodeSteps.walk nested 5 5 [4,1] [] = true := by decide +kernel",
            "example : CodeSteps.walk nested 1 5 [4,1] [] = false := by decide +kernel",
            f"example : CodeSteps.walk aborted 1 0 [] {paths[1]} = false := by decide +kernel",
        ])
        _check(lines)

    def test_entry_paths_operands_and_helper(self):
        raw = _helper()
        with patch.object(sources, "catalog", return_value={EXECUTOR: [SITE]}):
            rows, count = sources.entries(_images(raw))
        self.assertEqual(count, 1)
        lines = [
            flow.image(0, EXECUTOR, raw).source,
            "def compiled : List CodePolicy.Loaded := [⟨raw0,roots0,certified0⟩]",
            rows, sources.helpers(_images(raw)),
        ]
        # Check the operand and path predicates separately. Each changed
        # image gets fresh paths and a fresh raw instruction certificate.
        for i, (changed, operands, paths) in enumerate([
            (_helper(selection=(SELECT[0], 0x200A1700, *SELECT[2:])), "false", "true"),
            (_helper(selection=(0x20070900, *SELECT[1:])), "false", "true"),
            (_helper(entry="executor_config"), "true", "false"),
        ], 1):
            proposed, _ = sources.witnesses(EXECUTOR, changed, [SITE], i)
            lines += [
                flow.image(i, EXECUTOR, changed).source,
                proposed.split(f"theorem source{i}")[0],
                f"def x{i} : CodePolicy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
                f"example : (CodeEntry.cards x{i}).all (CodeEntry.checkCard x{i} selection{i}) "
                f"= {operands} := by decide +kernel",
                f"example : CodeEntry.rows x{i} selection{i} roots{i} writes{i} = {paths} := by decide +kernel",
            ]
        _check(lines)

    def test_state_schema_and_physical_coverage(self):
        lines = [
            "def indexRows : CodePhysical.Index := CodeCatalog.book.map fun c => "
            "(c.owner,[(c.pc, CodePolicy.number c.op)])",
            "example : CodeOrigins.aligned indexRows = true := by decide +kernel",
            "example : CodeOrigins.aligned indexRows.tail = false := by decide +kernel",
            'example : CodeOrigins.aligned (("other.owner",[(3,44)])::indexRows) = false := by decide +kernel',
        ]
        for i, (key, code, expected) in enumerate([
            (b"VaultAccount", 7, "true"), (b"OtherAccount", 7, "false"), (b"VaultAccount", 8, "false"),
        ]):
            # Regenerate the CRC and marked hash even for the altered literals.
            data = _file(_pointer(_frame(PATH, bytes([len(key)]) + key)),
                         _pointer(_frame(SCHEMA, BLOB[:-1] + bytes([code]), 0)))
            lines += [
                f'def f{i} : File := {{({data} : File) with owner := "n3x.n3x_hub"}}',
                f'example : CodeOrigin.named f{i} ("VaultAccount",.state 0 1) = {expected} := by decide +kernel',
            ]
        _check(lines)

    def test_router_direction_and_result_slot(self):
        # Isolate the route check from the separate proof of the child
        # binding. The synthetic receiver names the proposed destination.
        words = [RET] * 1743
        for first in (1577, 1684):
            words[first] = words[first + 57] = TRANSFER
            words[first + 20] = CALL
            # Load scalar 128, add to frame pointer, read the result.
            words[first + 21:first + 24] = [0x35050000, 0x01051F05, 0x30050500]
        code = pack(f"<{len(words)}I", *words)
        raw = _header(literal=pack("<Q", 128)) + code
        lines = [
            flow.image(0, ROUTER, raw).source,
            "def router : CodePolicy.Loaded := ⟨raw0,roots0,certified0⟩",
            "def receiver (base direction : Bool) (slot outputs : Nat) : CodeTargets.Receiver :=",
            "  let pc := CodeSwap.swap base",
            "  let name := CodeSwap.target direction",
            "  let call : CodeLink.Call := ⟨⟨pc,1,name⟩,⟨0,1,2,2,slot,outputs⟩,0,⟨name,0,2,outputs,false⟩,0⟩",
            '  ⟨⟨"PoolContract",0,19 <<< (5*pc),0,[call]⟩,router⟩',
        ]
        for side, other in [("true", "false"), ("false", "true")]:
            for target, offset, n, ok in [
                (side, 128, 1, "true"), (other, 128, 1, "false"),
                (side, 120, 1, "false"), (side, 128, 2, "false"),
            ]:
                lines.append(f"example : CodeSwap.check router (receiver {side} {target} {offset} {n}) "
                             f"{side} = {ok} := by decide +kernel")
        shifted = _header(literal=pack("<Q", 120)) + code
        lines += [
            f'def shifted : File := ⟨"{ROUTER}",{len(shifted)},0x{shifted[::-1].hex()},{len(raw)-len(code)}⟩',
            "example : CodeSwap.reload shifted true = false := by decide +kernel",
            "example : CodeSwap.ResultLoad raw0 true := CodeSwap.loaded (by decide +kernel)",
        ]
        _check(lines)

    def test_selected_values_and_private_inputs(self):
        # An arbitrary private word can affect irrelevant registers and
        # memory. Changing an actual quantity or omitting a call is visible.
        _check([
            flow.image(0, EXECUTOR, _helper()).source,
            """
def loaded : CodePolicy.Loaded := ⟨raw0,roots0,certified0⟩
def seed : CodeCatalog.Card :=
  ⟨"launchpad.liquidity_executor","move_seed",0,508,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩
example : seed ∈ CodeCatalog.book := by decide +kernel
theorem complete : CodeDelivery.Complete loaded.file seed :=
  ⟨CodeOrigin.selected (by decide +kernel), CodePublish.verified (by decide +kernel)⟩
def inputs (secret amount : Nat) : CodeSelection.Algebra Nat :=
  ⟨fun i => if i = 8 then amount else if i = 24 ∨ i = 23 ∨ i = 9 then i else secret,
    secret,0,fun _ => secret,fun _ _ => secret,fun _ => secret,fun _ _ => secret,secret,secret⟩
def host : CodePublish.Primitives Nat := ⟨id,id,fun _ w => w⟩
def see (secret amount : Nat) :=
  CodeDelivery.observe loaded.file seed (inputs secret amount) host id
theorem exactAmount (k k' n n' : Nat) : see k n = see k' n' ↔ n = n' := by
  have h := CodeExposure.exact (x := loaded) (y := loaded)
    (a := inputs k n) (b := inputs k' n') (p := host) (q := host) (v := id) (w := id)
    complete complete rfl (by intro h; contradiction) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  change see k n = see k' n' ↔ [24,23,9,n,0] = [24,23,9,n',0] at h
  simpa using h
example (k k' n : Nat) : see k n = see k' n := (exactAmount k k' n n).mpr rfl
example (k k' : Nat) (h : k ≠ k') : see k k ≠ see k' k' :=
  fun same => h ((exactAmount k k' k k').mp same)
example (k k' : Nat) : [see k 2, see k 3] ≠ [see k' 3, see k' 2] := by
  simp [exactAmount]
example (k k' : Nat) : [see k 2] ≠ [see k' 2, see k' 2] := by simp
            """,
        ])

    def test_verify_includes_source_proofs(self):
        images = _images(_helper())
        snapshot, nodes = Snapshot.read(ROOT), {}
        with (patch.object(flow, "projection", return_value=("initial", "flow")),
              patch.object(targets, "extend", return_value=("targetProofs", "targets")),
              patch.object(sources, "catalog", return_value={EXECUTOR: [SITE]}),
              patch.object(sources.asset_bindings, "check") as bindings,
              patch.object(sources, "extend", wraps=sources.extend) as source_check,
              patch.object(flow.access, "check_bundle") as kernel):
            result = flow.verify(images, snapshot, nodes, [])
            self.assertIn("DLMM pool entrypoints, planner instruction ranges and arithmetic fragments", result)
            self.assertIn("private transfer helpers, vault principal methods, all RWA writers, errors and read-only methods, bridge asset methods, conditional escrow writers and views", result)
            self.assertIn("intent router and referral registry entrypoints", result)
            self.assertIn("operator registry entrypoints", result)
            self.assertIn("farm and cover entrypoints", result)
            self.assertIn("launchpad executor entrypoints and pool bindings", result)
            self.assertIn("portfolio margin entrypoints", result)
            source_check.assert_called_once_with("targetProofs", images, snapshot, nodes)
            bindings.assert_called_once_with(snapshot, nodes)
            kernel.assert_called_once()
            proof = kernel.call_args.args[0]
            self.assertEqual(len(sources.MOVES), 15)
            for name in (*sources.move_certificates()[1], "sourceRows", "helpers", "selectedWrites", "routerSwaps", "userAliases",
                         "privateReturns", "computedHelpers", "earlierValues", "reachableValues",
                         "typedValues", "saleInputs", "activationRanks", "classifiedWrites",
                         "quoteCalls", "quoteLiterals", "quotePrograms", "quoteBinding",
                         "basketFields", "basketPrograms", "routePrograms", "routeRecords",
                         "routeMirrors", "routeControls", "routeBundle", "binPrograms", "binCorrect",
                         "poolErrors", "poolPrograms", "movePrograms", "vaultPrograms", "rwaPrograms", "rwaViews", "bridgePrograms", "bridgeRetirements",
                         "escrowPrograms", "escrowSetup", "intentPrograms", "referralPrograms", "operatorPrograms", "farmPrograms", "coverPrograms", "seedPrograms", "seedTargets", "marginPrograms"):
                self.assertIn(f"theorem {name} ", proof)
                self.assertIn(f"`{name}", proof)
            kernel.reset_mock()
            changed = _edit(snapshot, "deposit_and_mint", "let user = context::authority();", "let user = other;")
            with self.assertRaisesRegex(ValueError, "authority alias"):
                flow.verify(images, changed, nodes, [])
            kernel.assert_not_called()


if __name__ == "__main__":
    unittest.main()
