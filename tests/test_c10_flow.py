# SPDX-License-Identifier: Apache-2.0
"""C10 edge, syscall and source-policy certificates on small complete images."""
from pathlib import Path
from struct import pack
import sys
from types import SimpleNamespace
import unittest
from contextlib import ExitStack
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_c10_header import _fields, _header, _row, artifact

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_c10 as flow
from check_asset_access import Function, check_bundle
from verify_contract_proofs import Images

RET, HALT = 0x48004000, 0x49000000
TRANSFER, CALL, ABORT = 0x6000002c, 0x600000a9, 0x60000004
POOL, ROUTER = "dlmm.dlmm_pool", "dlmm.dlmm_router"


def code(*words):
    return artifact(pack(f"<{len(words)}I", *words))


def projection(pool, router):
    nodes = {POOL + ".main": Function("kotoage", "assetOps", ["transfer"], []),
             ROUTER + ".main": Function("kotoage", "assetOps", [], [POOL + ".main"])}
    images = Images({k: {"artifact_hex": data.hex()} for k, data in ((ROUTER, router), (POOL, pool))},
                    {POOL: [], ROUTER: [POOL]})
    snap = SimpleNamespace(origins=lambda: {"burn": [], "mint": [], "register": [],
                                            "transfer": sorted(nodes)})
    return flow.instruction_projection(images, snap, nodes, sorted(nodes))[0]


class C10Flow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Trace", "SoraSwap.CodeC10Predicates",
                           "SoraSwap.CodeC10ByteExamples", "SoraSwap.CodeC10FrameExamples",
                           "SoraSwap.CodeC10GuestAssets", "SoraSwap.CodeC10MemoryChecks",
                           "SoraSwap.CodeC10LiteralLoads")
        cls.pool = code(0x45ffc002, ABORT, 0x46080002, RET, TRANSFER, RET)
        cls.router = code(CALL, RET)

    def test_join(self):
        proof = projection(self.pool, self.router)
        self.assertIn("`instructionTrace", proof)
        self.assertIn("`exact_register", proof)
        check_bundle(proof, ROOT / "formal")

    def test_custody_requires_current_images(self):
        with ExitStack() as mocks:
            for family in ("values", "ranks", "helpers", "issue"):
                mocks.enter_context(patch(f"check_c10_{family}.certificates", return_value=("", ())))
            proof = flow.activations("", Images({}, {}))
        self.assertIn("import SoraSwap.CodeC10Custody", proof)
        for name, kind, theorem in (("custodySites", "Static", "receipt"),
                                    ("custodyEvents", "Captured", "captured")):
            self.assertIn(f"theorem {name} : CodeC10Custody.{kind} compiled bundle targetCalls :=\n"
                          f"  CodeC10Custody.{theorem} imageCoverage", proof)
            self.assertIn("`" + name, proof)

    def test_byte_replay_and_predicates(self):
        pool = code(0x40100002, ABORT, 0x46080002, RET, TRANSFER, RET)
        router = code(0x4310c002, ABORT, CALL, RET)
        imgs = Images({ROUTER: {"artifact_hex": router.hex()}, POOL: {"artifact_hex": pool.hex()}},
                      {POOL: [], ROUTER: [POOL]})
        self.assertEqual(flow.predicate_mask(pool), "(⟨0x4,[]⟩,3)")
        self.assertEqual(flow.predicate_mask(router), "(⟨0x0,[(2,3)]⟩,2)")
        src = "\n".join(["import SoraSwap.CodeC10Predicates", "import SoraSwap.CodeC10FrameReturn",
                         projection(pool, router),
                         flow.predicates(imgs), """
open CodeC10BytePC CodeC10ByteTrace CodeC10ControlStep
def entry : Root := ⟨"main",0,1⟩
def clearBank : Bank := fun _ => 0
def arrived : Trail :=
  ⟨⟨address raw1 4,[address raw1 3]⟩,[address raw1 2,address raw1 0],some (address raw1 3)⟩
example : replay raw1 entry [clearBank,clearBank] = some arrived ∧
    fetchAt raw1 arrived.frame.pc = some (.syscall 0x2c) ∧
    replay raw1 entry [(fun _ => 1),clearBank] = none := by decide +kernel
example : Path raw1 entry arrived (state raw1 arrived) (previous raw1 arrived) :=
  (reconstruct certified1 (r := entry) List.mem_cons_self
    (bs := [clearBank,clearBank]) (t := arrived) (by decide +kernel)).1
def poolImage : CodeC10Policy.Loaded := ⟨raw1,roots1,certified1⟩
def frame : CodeC10FrameAccess.Frame := ⟨⟨0x300000,0x300010⟩,⟨0,0⟩,⟨8,16⟩,1⟩
def stored : List CodeC10Region.Store := [⟨⟨8,16⟩,fun _ => 42⟩]
def privateExit : Bank :=
  fun i => if i = 1 then address raw1 3 else if i = 10 then 8 else if i = 11 then 1 else 0x300010
def exitSite : Trail := ⟨⟨address raw1 5,[address raw1 3]⟩,address raw1 4::arrived.prior,none⟩
example : CodeC10FrameReturn.Released (top := 0x300010) poolImage exitSite frame stored
    privateExit (.go ⟨address raw1 3,[]⟩ none) :=
  CodeC10FrameReturn.release (r := entry) (bs := [clearBank,clearBank,clearBank])
    List.mem_cons_self (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : CodeC10FrameReturn.close poolImage exitSite frame [] privateExit = none := by decide +kernel
"""])
        check_bundle(src, ROOT / "formal")
        for old, new in [("⟨0x4,[]⟩", "⟨0x0,[]⟩"), ("[(2,3)]", "[(3,2)]"),
                         ("⟨0x4,[]⟩,3", "⟨0x4,[]⟩,2"), (",(⟨0x4,[]⟩,3)", "")]:
            with self.subTest(edit=old):
                self.assertIn(old, src)
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(src.replace(old, new), ROOT / "formal")

    def test_computed_guest(self):
        def image(words, roots):
            vector = pack("<Q", 1) + _fields(_row(b"main", 0))
            empty = b"CS1\0" + bytes(8)
            unit = b"CS1\0" + pack("<Q", 1) + b"\x06"
            rows = [_fields(pack("<Q", i * 4), pack("<I", 16), empty, unit) for i in roots]
            calls = pack("<Q", len(rows)) + _fields(*rows)
            body = _fields(b"A", b"B", flow.c10_header.ABI, bytes(8), *[b"X"] * 4,
                           vector, calls, *[b"Y"] * 4)
            return _header(body) + pack(f"<{len(words)}I", *words)

        def add(dst, base, immediate=0):
            return 0x20000000 | dst << 19 | base << 14 | immediate

        # Save the result pointer, build a transfer window, return one initialized word.
        words = [add(16, 12), add(10, 0, 3), add(11, 0, 4), add(12, 0, 5),
                 add(13, 0, 7), add(14, 0), TRANSFER, add(10, 16), add(11, 0, 1),
                 0x31040000, RET]
        pool = image(words, [0])
        router = image([0x46080002, RET, CALL, RET], [0, 2])

        def proof(p, r):
            imgs = Images({ROUTER: {"artifact_hex": r.hex()}, POOL: {"artifact_hex": p.hex()}},
                          {POOL: [], ROUTER: [POOL]})
            return "\n".join(["import SoraSwap.CodeC10GuestAssets", "import SoraSwap.CodeC10LiteralLoads",
                              projection(p, r),
                              flow.guest(imgs)])

        src = proof(pool, router)
        self.assertIn("`guestCatalog", src)
        for name in ("literalCheck0", "literalCheck1", "literalTables", "literalLoads"):
            self.assertIn("`" + name, src)
        self.assertIn("`guestAssets", flow.guest_assets())
        self.assertIn("`resultDisclosure", flow.guest_assets())
        arguments = flow.writer_arguments()
        self.assertIn("`writerArguments", arguments)
        self.assertIn("`abiChecked", arguments)
        self.assertIn("CodeC10ArgumentAdmission.available abiChecked writerArguments linkedChain", arguments)
        children = flow.child_arguments()
        self.assertIn("CodeC10ChildSchema.Verified compiled targetCalls", children)
        self.assertIn("CodeC10ChildSchema.done (by decide +kernel)", children)
        self.assertIn("`childSchemas", children)
        for start in (0, 3, 5, 6, 19):
            self.assertIn(f"CodeC10ChildSchema.nextInterval childInterval{start}", children)
            self.assertIn(f"`childInterval{start}", children)
        returns = flow.child_results()
        self.assertIn("CodeC10DeliverySchema.Verified compiled targetCalls", returns)
        self.assertIn("CodeC10DeliverySchema.done (by decide +kernel)", returns)
        self.assertIn("`deliverySchemas", returns)
        for start in (0, 3, 5, 6, 19):
            self.assertIn(f"CodeC10DeliverySchema.nextInterval deliveryInterval{start}", returns)
            self.assertIn(f"`deliveryInterval{start}", returns)
        outcomes = flow.outcomes(20)
        self.assertIn("CodeC10RollbackCatalog.Verified compiled bundle", outcomes)
        self.assertIn("CodeC10RollbackCatalog.done (by decide +kernel)", outcomes)
        self.assertIn("`outcomeCatalog", outcomes)
        for start in range(20):
            self.assertIn(f"CodeC10RollbackCatalog.interval compiled bundle {start} 1 :=", outcomes)
            self.assertIn(f"CodeC10RollbackCatalog.nextInterval outcomeInterval{start}", outcomes)
            self.assertIn(f"`outcomeInterval{start}", outcomes)
        self.assertIn("`writerAdmission", arguments)
        self.assertIn("CodeC10ArgumentCatalog.done (by decide +kernel)", arguments)
        for start in range(0, 87, 5):
            self.assertIn(f"CodeC10ArgumentCatalog.interval compiled {start} 5", arguments)
            self.assertIn(f"nextInterval writerInterval{start}", arguments)
        journal = flow.guest_journal()
        for name in ("guestJournal", "guestLedger", "guestIsolation",
                     "guestConfidentiality", "sequenceDisclosure"):
            self.assertIn(f"`{name}", journal)
        check_bundle(src + """
open CodeC10Guest
def env : Context := ⟨⟨raw1,roots1,certified1⟩,10000,fun n id b port =>
  if n = 0 ∧ id = 0x2c ∧ CodePublish.frame id b = [3,4,5,7,0] ∧
     port 0x100000 = none ∧ port (top 10000 - 8) = none
  then some ⟨[],[]⟩ else none⟩
def seed : CodeC10ControlStep.Bank := fun i =>
  if i = 12 then 0x100000 else if i = 13 then 1 else 0
def outcome (n : Nat) :=
  (result env ⟨"main",0,1⟩ seed (fun _ => 0x5a) n).map
    (fun w => (w.range, CodeC10WordMemory.load w.byteAt 0))
example : outcome 10 = some (⟨0x100000,0x100008⟩,0) := by decide +kernel
example : outcome 9 = none ∧ outcome 11 = none := by decide +kernel
""", ROOT / "formal")
        # The control projection accepts these words. Data coverage rejects
        # a missing private target, a duplicated row and a wrong literal kind.
        for p, r in [(pool, image([0x46080002, RET, CALL, RET], [0])),
                     (image(words, [0, 0]), router),
                     (image([0x34800000, *words[1:]], [0]), router)]:
            with self.subTest(lengths=(len(p), len(r))):
                check_bundle(projection(p, r), ROOT / "formal")
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(proof(p, r), ROOT / "formal")

    def test_wrong_plans(self):
        for pool, router in ((code(RET), self.router),
                             (code(ABORT, TRANSFER, RET), self.router),
                             (self.pool, code(TRANSFER, RET)),
                             (code(0x60000022, TRANSFER, RET), self.router)):
            with self.subTest(pool=pool[-8:], router=router[-8:]):
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(projection(pool, router), ROOT / "formal")

    def test_tampering(self):
        src = projection(self.pool, self.router)
        for before, after in [
            ('"dlmm.dlmm_router.main", true, .assetOps', '"dlmm.dlmm_router.main", false, .assetOps'),
            ('"dlmm.dlmm_pool.main", true, .assetOps', '"dlmm.dlmm_pool.main", true, .admin'),
            ("def labels1 : Nat := ", "def labels1 : Nat := 0 * "),
            ("(44,[2, 4])", "(44,[1, 4])"),
            ('⟨"main",0,1⟩', '⟨"main",0,3⟩'),
            ('⟨"main",0,1⟩', '⟨"main",16,1⟩'),
            ("480040006000002c", "4800400060000023"),
        ]:
            with self.subTest(edit=before):
                self.assertIn(before, src)
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(src.replace(before, after, 1), ROOT / "formal")

    def test_unreachable_instructions(self):
        checks = [flow.PRELUDE, "open SoraSwap.CodeC10Flow"]
        # No edge reaches word 1. Even without effects its encoding must be valid.
        for w in [0x60000000, 0x60000003, 0x600000fd, 0x6001002c, 0x6200002c,
                  0x60000024, 0x600000a0, 0x61000000, 0x48000100, 0x46100001,
                  0x49000001, 0x01000001, 0x25000040, 0x34010000, 0x0c000001]:
            value = HALT + (w << 32) + (RET << 64)
            checks.append(f"example : check ⟨3,{value}⟩ 0 2 = false := by decide +kernel")
        checks += [
            "example : check ⟨2,0x4800400046080001⟩ 0 1 = true := by decide +kernel",
            "example : check ⟨1,0x46080000⟩ 0 0 = false := by decide +kernel",
            "example : check ⟨1,0x46000000⟩ 0 0 = true := by decide +kernel",
            "example : check ⟨1,0x60000004⟩ 0 0 = true := by decide +kernel",
            "example : check ⟨1,0x4affffff⟩ 0 0 = false := by decide +kernel",
        ]
        check_bundle("\n".join(checks), ROOT / "formal")

    def test_signed_offsets_and_services(self):
        checks = [flow.PRELUDE, "open SoraSwap.CodeC10Control"]
        for tag, width, kind in [*((i << 24, 14, "branch") for i in range(0x40, 0x46)),
                                 (0x46000000, 19, "jump"), (0x46080000, 19, "call"),
                                 (0x4a000000, 24, "jump"), (0x4b000000, 24, "call")]:
            pc = 1 << (width - 1)
            for d in (-pc, -1, 0, 1, pc - 1):
                word = tag | (d % (2 * pc))
                want = {"branch": (pc + 1, pc + d), "jump": (pc + d,),
                        "call": (pc + d, pc + 1)}[kind]
                self.assertEqual(flow.outgoing(pc, word), want)
                checks.append(f"example : control {pc} {word} = .{kind} {pc + d} := by decide +kernel")
        for number in (4, 0x10004, 0x1014a, 0xabcd2c, 0xffffff):
            w = 0x60000000 | number
            self.assertEqual(flow.service(w), number)
            self.assertEqual(flow.outgoing(1, w), () if number == 4 else (2,))
            checks.append(f"example : control 1 {w} = .host {number} := by decide +kernel")
        self.assertIsNone(flow.service(0x6200002c))
        check_bundle("\n".join(checks), ROOT / "formal")

    def test_inventory(self):
        for word in (0x4607ffff, 0x40000002, 0x4affffff):
            with self.assertRaisesRegex(ValueError, "out of bounds"):
                flow.image(1, POOL, code(word, RET))
        with self.assertRaisesRegex(ValueError, "link register"):
            flow.image(1, POOL, code(0x46100001, RET))
        with self.assertRaisesRegex(ValueError, "C10 entrypoints"):
            flow.projection(Images({POOL: {"artifact_hex": self.pool.hex()}}, {POOL: []}), None, {}, [])
        snap = flow.Snapshot.read(ROOT)
        with self.assertRaisesRegex(ValueError, "differ"):
            flow.read_build(flow.Snapshot(b"", snap.policy, snap.asset_roots, snap.sources), ROOT)


if __name__ == "__main__":
    unittest.main()
