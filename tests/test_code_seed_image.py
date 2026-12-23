# SPDX-License-Identifier: Apache-2.0
"""Current C10 executor and DLMM imports, plus synthetic CodeSeed fixtures."""
import os
from pathlib import Path
import re
from struct import pack, unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _tag
from test_code_binding import BINDING, PATH, _frame, _pointer
from test_code_header import ABI, _body, _fields, _header, _row
from test_code_move_image import ERROR, QUANTITY, _error, _variant
from test_code_plan_image import _number
from test_code_pool_inverse import _signature
from test_code_route_record import NAME, _image, _vector
from test_code_signature import _method
import c10_header
import check_c10 as flow
import check_c10_selectors as selectors
import check_c10_targets as targets
import check_c10_writes as writes
import code_digest
from check_asset_access import bundle_declarations, check_bundle, graph
from check_c10_targets import artifact_hash
from code_header import _fields as compact_fields, parse as parse_fixture
from verify_contract_proofs import Images, Snapshot

ROOT = Path(__file__).resolve().parents[1]
BUILD = os.environ.get("SORASWAP_C10_ARTIFACTS")
DIRECTORY = Path(BUILD).resolve() if BUILD else ROOT / "artifacts/compiled"
ARTIFACT = DIRECTORY / "launchpad/liquidity_executor.to"
POOL = DIRECTORY / "dlmm/dlmm_pool.to"
HAS_CURRENT = bool(BUILD) or ARTIFACT.exists() or POOL.exists()
EXECUTOR = "launchpad.liquidity_executor"
CHILD = "dlmm.dlmm_pool"
C10_PUBLIC = {
    "hajimari": 134, "execution_account": 43, "set_nested_transfer_permission": 800,
    "main": 443, "set_paused": 896, "executor_config": 53, "seed_count": 524,
    "liquidity_state": 389, "seed_liquidity": 542,
}


def current() -> str:
    """Lean CodeC10Image.File for the selected executor, with validated C10 extent."""
    raw = ARTIFACT.read_bytes()
    _, offset, _ = c10_header.parse(raw)
    return f'⟨"{EXECUTOR}",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'


def selector_edits(raw: bytes, ordinal: int) -> list[int]:
    """Byte positions within the selected C10 seed descriptor and permission."""
    body = raw[96:96 + int.from_bytes(raw[79:87], "little")]
    cntr = compact_fields(body, 14)
    permission = selectors._vector(cntr[5])[1]
    row = selectors._vector(cntr[8])[ordinal]
    parts = compact_fields(row, 13)
    # Flip the instance scope, kind, argument name in both metadata fields,
    # result type in both fields, and the final byte of the named grant.
    base = 96 + body.index(row)
    offsets = [base + len(_fields(*parts[:i+1])) - len(parts[i]) for i in range(7)]
    return [96 + body.index(permission) + len(permission) - 4, offsets[1],
            offsets[2] + parts[2].index(b"amount_in"), offsets[3] + parts[3].index(b"min_out"),
            offsets[4] + parts[4].index(b"quantity"), offsets[5] + len(parts[5]) - 4,
            offsets[6] + len(parts[6]) - 1]


C10_CHECKS = """
open CodeC10TargetRows (Call Bound)

example : CodeC10Special.check raw0 .seed = true := by decide +kernel
theorem poolCalls : CodeC10Targets.Result [raw1] bundle raw0 roots0 group.calls :=
  CodeC10Targets.parent (g := group) (depth := depth) (rows := rows)
    (List.mem_singleton.mpr rfl) (by decide +kernel) digest1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem release : CodeC10SeedRelease.Verified raw0 raw1 bundle roots0 :=
  CodeC10SeedRelease.verified (by decide +kernel) poolCalls
theorem selectors : CodeC10SeedSelectors.Verified raw0 raw1 bundle roots0 :=
  CodeC10SeedSelectors.verified release (by decide +kernel)
example : CodeC10SeedABI.poolDigest raw0 = digest := release.digest.trans digest1

-- Check the selector projection itself, independently of checksum rejection.
def editMetadata (f : File) (i : Nat) := {f with raw := f.raw ^^^ (1 <<< (8*i))}
example : (parentEdits.all fun i =>
    !CodeC10SeedSelectors.check (editMetadata raw0 i) raw1) = true := by decide +kernel
example : (poolEdits.all fun i =>
    !CodeC10SeedSelectors.check raw0 (editMetadata raw1 i)) = true := by decide +kernel

namespace TwoSales
open SeedPostedExamples
open CodeC10SeedLedger (step)
def openingStore : CodeSeedAdmin.Store 4 :=
  ⟨⟨0,3,2,1,[1,2,3],10,20⟩,true,false,start.totals,start.slot⟩

example (p : SignerTimeline.Population) :
    ∃ final, CodeSeedGate.Consistent manager paid final ∧
      CodeC10SeedDisclosure.compare raw0 openingStore final 0 3 =
        some ⟨2,2*unit,4*unit,6*unit,3⟩ := by
  have initial : CodeSeedGate.Consistent manager start openingStore :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have scanned : PostedHistory.scan (step raw0 policy manager) start
      (PostedHistory.posted start.ledger (history p)) = some paid := by
    rw [CodeC10SeedLedger.history selectors.release.program]
    exact (replay p).1
  obtain ⟨_,_,credits,_,totals,closed,visible⟩ :=
    CodeC10SeedTotals.window selectors.release ready scanned openingStore initial
  refine ⟨_,closed,?_⟩
  have b : 2*unit = 0 + (credits.map CodeSeedAccounting.Credit.base).sum := totals.base
  have q : 4*unit = 0 + (credits.map CodeSeedAccounting.Credit.quote).sum := totals.quote
  have s : 6*unit = 0 + (credits.map CodeSeedAccounting.Credit.shares).sum := totals.shares
  simp only [Nat.zero_add] at b q s
  rw [visible,totals.length,← b,← q,← s]
  rfl
end TwoSales

def counts (c : Call) :=
  (CodeC10Directory.lookup raw1 (c.address / 4)).any fun d =>
    d.args == (if c.site.pc == 677 then 2 else 0) && d.results == 1 &&
    CodeC10Literals.scalar raw0 c.inputs == some d.args &&
    CodeC10Literals.scalar raw0 c.outputs == some d.results
example : group.calls.all counts = true := by decide +kernel

def flipped (pc : Nat) : File :=
  {raw0 with raw := raw0.raw ^^^ (1 <<< (8*raw0.offset+32*pc))}
def edits (c : Call) : List Call := [
  {c with site := {c.site with pc := c.site.pc+1}},
  {c with site := {c.site with name := c.site.name ++ "_changed"}},
  {c with index := c.index+1}, {c with argReg := c.argReg+1},
  {c with inputs := c.inputs+1}, {c with frame := c.frame+8},
  {c with outputs := c.outputs+1}, {c with ordinal := c.ordinal+1},
  {c with method := c.method ++ "_changed"}, {c with address := c.address+4}]
def rejects (c : Call) :=
  !decide (Bound raw0 raw1 (digest+1) c) &&
    ((edits c).all fun bad => !decide (Bound raw0 raw1 digest bad)) &&
    ((List.range 6).all fun i => !decide (Bound (flipped (c.site.pc-i)) raw1 digest c))
example : group.calls.all rejects = true := by decide +kernel
example : CodeC10Special.check (flipped 501) .seed = false := by decide +kernel
"""


# Synthetic CodeSeed machine tests use their own instructions and fixture format.
SOURCE = (ROOT / "contracts/launchpad/liquidity_executor.ko").read_text()
PUBLIC = {
    "execution_account": 43, "executor_config": 53, "hajimari": 134, "liquidity_state": 394,
    "main": 448, "seed_count": 531, "seed_liquidity": 549,
    "set_nested_transfer_permission": 809, "set_paused": 907,
}
SECTIONS = [
    (1, "ownerCheck", 48, [], []), (43, "subject", 16, [], [7]),
    (53, "config", 96, [], [13, 8, 8, 7, 7, 7, 7, 0]),
    (134, "initSeed", 96, [13, 8, 8, 7, 7], []),
    (394, "state", 64, [], [0, 2, 2, 2, 0]), (448, "main", 32, [], [0]),
    (466, "move", 64, [7, 7, 8, 2], []), (531, "count", 32, [], [0]),
    (549, "seed", 128, [2, 2], [2]), (809, "permission", 96, [5, 3], []),
    (907, "pause", 80, [0], []),
]
INDICES = [16, 0, 9, 12, 4, 6, 8, 10, 11, 18, 21, 22, 23, 24]
TAGS = {1: 7, 5: 6, 7: 8, 13: 0, 20: 2}
MODEL = """
import SoraSwap.CodeSeedLink
open SoraSwap CodeSeedBlocks CodeSeedABI
open CodeSeedLink (Target Same)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def flipWord (f : CodeImage.File) (pc : Nat) := {f with raw := f.raw ^^^ (1 <<< (8*f.offset+32*pc))}
"""
LINK = """
def seedCall : CodeLink.Call :=
  ⟨⟨685,1,"dlmm.dlmm_pool.seed_launchpad_liquidity"⟩,⟨4,5,27,2,112,1⟩,5,
    ⟨"seed_launchpad_liquidity",29616,2,1,false⟩,0⟩
def accountCall : CodeLink.Call :=
  ⟨⟨867,2,"dlmm.dlmm_pool.execution_account"⟩,⟨4,5,33,0,80,1⟩,1,
    ⟨"execution_account",13328,0,1,true⟩,1⟩
def poolEntries : List AssetAccess.Entry :=
  [⟨seedCall.site.name,true,.assetOps,.none⟩,⟨accountCall.site.name,false,.anyone,.none⟩]
def calls : CodeLink.Group :=
  ⟨"PoolContract",0,(18 <<< (5*685)) + (13 <<< (5*867)),0,[seedCall,accountCall]⟩
def accepts (f pool : CodeImage.File) (digest : Nat) (c : CodeLink.Call) :=
  CodeLink.accept f pool poolEntries digest calls c
#guard decide (Same .seed seedCall) && decide (Same .account accountCall)
#guard CodeSignature.inspect pool 5 == some Target.seed.signature
#guard CodeSignature.inspect pool 1 == some Target.account.signature
#guard calls.calls.all fun c => accepts image pool digest c &&
  !accepts image pool (digest+1) c && !accepts (flipWord image c.site.pc) pool digest c
#guard !CodeLink.accept image pool poolEntries digest {calls with key := "Other"} seedCall
#guard !CodeLink.accept image pool poolEntries.reverse digest calls accountCall
#guard !CodeLink.accept image pool poolEntries digest {calls with distances := 0} accountCall
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeSeedBlocks.lean").read_text()
    words = [0x49000000]
    for pc, name, *_ in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        assert len(words) == pc
        words.extend(int(word, 16) for word in body.split(","))
    assert len(words) == 1006
    return words


def _errors():
    enum, = re.findall(r"error enum LaunchpadLiquidityExecutorError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 10
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"LaunchpadLiquidityExecutor::LaunchpadLiquidityExecutorError")


def _pool():
    # Six ABI rows with the two imported methods at their real byte offsets.
    entries = [_row(b"hajimari", 14220), _method("execution_account", (), (7,), kind=1, pc=13328),
               _row(b"main", 16732), _row(b"add_position_liquidity", 124), _row(b"seed_bin", 29328),
               _method("seed_launchpad_liquidity", (("amount_in", 2), ("min_out", 2)), kind=0, pc=29616)]
    return _header(_body(_fields(*entries), len(entries))) + bytes(29620)


def _binding(digest, ordinal):
    data = b"\x20" + digest.to_bytes(32, "little") + b"\x04" + pack("<I", ordinal)
    return _pointer(_frame(BINDING, data))


def _table():
    slots = [None] * 35
    for i, tag in TAGS.items():
        slots[i] = _tag(tag)
    for i, name in zip(INDICES, re.findall(r"state \w+ (\w+);", SOURCE), strict=True):
        slots[i] = _pointer(_frame(PATH, _fields(name.encode())))
    for i, n in [(3, 1), (14, 8), (25, 5), (26, 4), (28, 2), (29, 128), (30, 0)]:
        slots[i] = n
    for i, name in [(31, b"name"), (32, b"CanTransferAsset"), (34, b"invalid")]:
        slots[i] = _pointer(_frame(NAME, _fields(name)), 3)
    digest = artifact_hash(_pool())
    slots[27], slots[33] = _binding(digest, 5), _binding(digest, 1)
    slots[2] = _pointer(_frame(ERROR, _errors()))
    slots[15], slots[17] = _number(1), _number(0)
    slots[19] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    assert None not in slots
    return slots


def _calls(wrong=None):
    calls = []
    for pc, _, frame, args, results in SECTIONS:
        raw = b"".join(bytes([5, tag]) for tag in results) or bytes([6])
        if len(results) > 1:
            raw = bytes([1, len(results), 0, 0, 0]) + raw
        if pc == wrong:
            raw = bytes([6]) if results else bytes([5, 2])
        calls.append(_signature(pc, frame, args, raw, 1 if len(results) < 2 else 1 + len(results)))
    return calls


def _seed(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(_errors() if declared is None else declared, b"x", b"y")
    body = _fields(_fields(b"LaunchpadLiquidityExecutor"), b"k", ABI, bytes(8), b"x", b"y",
                   bytes(8), bytes(8), entries, _vector(*(_calls() if calls is None else calls)),
                   bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "launchpad.liquidity_executor")


def _link(image, pool):
    digest = artifact_hash(pool)
    offset = parse_fixture(pool)[1]
    child = f'⟨"dlmm.dlmm_pool",{len(pool)},0x{pool[::-1].hex()},{offset}⟩'
    return (MODEL + f"def image : CodeImage.File := {image}\ndef pool : CodeImage.File := {child}\n"
            + f"def digest : Nat := {digest:#x}\n" + LINK)


class SeedImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedLink")

    @unittest.skipUnless(HAS_CURRENT, "no retained C10 executor or pool")
    def test_retained_sections_and_pool_bindings(self):
        build_lean_modules("SoraSwap.CodeC10Entry", "SoraSwap.CodeC10SpecialImage",
                           "SoraSwap.CodeC10Targets", "SoraSwap.CodeC10Directory",
                           "SoraSwap.CodeC10SeedSelectors", "SoraSwap.CodeC10SeedTotals",
                           "SoraSwap.SeedPostedExamples")
        raw = ARTIFACT.read_bytes()
        pool = POOL.read_bytes()
        _, offset, entries = c10_header.parse(raw)
        _, child_offset, child_entries = c10_header.parse(pool)
        self.assertEqual(entries, [(name, 4 * pc) for name, pc in C10_PUBLIC.items()])
        self.assertEqual(len(raw), offset + 4 * 992)
        words = list(unpack_from("<992I", raw, offset))
        self.assertEqual([i for i, w in enumerate(words) if w == 0x600000a9], [677, 857])
        self.assertEqual([i for i, w in enumerate(words) if w == 0x6000002c], [501])
        digest = artifact_hash(pool)
        # The C10 count operands here are literal indices. Lean also checks
        # the actual counts against both callable descriptors below.
        for pc, expected, child_entry in [
            (677, targets.Call(27, 6, 28, 112, 3, 5), ("seed_launchpad_liquidity", 26252)),
            (857, targets.Call(32, 6, 29, 80, 3, 1), ("execution_account", 11924)),
        ]:
            with self.subTest(pc=pc):
                target = targets.candidate(raw, words, pc, digest)
                self.assertEqual(target, expected)
                self.assertEqual(child_entries[target.ordinal], child_entry)
                with self.assertRaisesRegex(ValueError, "another child artifact"):
                    targets.candidate(raw, words, pc, artifact_hash(pool + bytes(1)))

        snapshot = Snapshot.read(ROOT)
        nodes = graph(snapshot)
        images = Images({EXECUTOR: {"artifact_hex": raw.hex()}, CHILD: {"artifact_hex": pool.hex()}},
                        {EXECUTOR: [CHILD], CHILD: []})
        parent = targets.parent(images, nodes, EXECUTOR)
        self.assertEqual((parent.sites, parent.pairs, parent.methods), (2, 2, 2))
        direct, count = writes.witnesses(EXECUTOR, raw, writes.catalog()[EXECUTOR], 0)
        self.assertEqual(count, 1)
        proof = flow.image(0, EXECUTOR, raw)
        self.assertIn(f"def raw0 : File := {current()}\n", proof.source)
        check_bundle("\n".join([
            "import SoraSwap.CodeC10Entry", "import SoraSwap.CodeC10Targets",
            "import SoraSwap.CodeC10SpecialImage", "import SoraSwap.CodeC10Directory",
            "import SoraSwap.CodeC10SeedSelectors", "import SoraSwap.CodeC10SeedTotals",
            "import SoraSwap.SeedPostedExamples",
            "open SoraSwap SoraSwap.CodeC10Image", "set_option Elab.async false",
            *bundle_declarations(nodes, snapshot.origins()),
            "set_option maxRecDepth 65536", "set_option maxHeartbeats 60000000",
            proof.source, direct,
            f'def raw1 : File := ⟨"{CHILD}",{len(pool)},0x{pool[::-1].hex()},{child_offset}⟩',
            code_digest.declarations(1, pool),
            f"def group : CodeC10TargetRows.Group := {parent.group}",
            f"def rows : List CodeC10TargetRows.Row := {parent.rows}",
            f"def digest : Nat := {digest:#x}",
            f"def depth : Nat := {parent.depth}",
            f"def parentEdits : List Nat := {selector_edits(raw, 8)}",
            f"def poolEdits : List Nat := {selector_edits(pool, 5)}",
            C10_CHECKS,
        ]), ROOT / "formal")
        snapshot.verify_current(ROOT)
        self.assertEqual((raw, pool), (ARTIFACT.read_bytes(), POOL.read_bytes()))

    def test_nested_call_targets_and_operand_mutations(self):
        check_bundle(_link(_seed(_table(), _words()), _pool()) + """
#guard !decide (Same .account seedCall) && !decide (Same .seed accountCall)
def edits (c : CodeLink.Call) := [
  {c with site := {c.site with pc := c.site.pc+1}},
  {c with site := {c.site with name := c.site.name ++ "_changed"}},
  {c with shape := {c.shape with key := 6}},
  {c with shape := {c.shape with schema := 7}},
  {c with shape := {c.shape with offset := c.shape.offset+8}},
  {c with shape := {c.shape with binding := 2}},
  {c with ordinal := c.ordinal+1},
  {c with sig := {c.sig with pc := c.sig.pc+4}},
  {c with sig := {c.sig with view := !c.sig.view}}]
#guard [(Target.seed,seedCall),(.account,accountCall)].all fun (t,c) =>
  (edits c).all fun bad => !decide (Same t bad) && !accepts image pool digest bad
#guard calls.calls.all fun c =>
  !accepts image pool digest {c with shape := {c.shape with inputs := 1}} &&
  !accepts image pool digest {c with shape := {c.shape with outputs := 2}}
#guard [667,670,677,678,680,682,683,684].all fun pc =>
  !accepts (flipWord image pc) pool digest seedCall
#guard [854,857,862,864,865,866].all fun pc =>
  !accepts (flipWord image pc) pool digest accountCall
""", ROOT / "formal")

    def test_section_boundaries_transfers_and_helpers(self):
        starts = [pc for pc, *_ in SECTIONS]
        edits = starts + [pc-1 for pc in starts[1:]] + [1005, 508, 639, 666, 685, 826, 867, 1004]
        check_bundle(MODEL + f"def image : CodeImage.File := {_seed(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
#guard decide (load image = known) && signatures image && dataOK image && decide (errorLiteral image)
#guard (CodeImage.text image).size == 1006 && (known.sections.flatMap Prod.snd).length == 1005
#guard CodeHeader.entries (CodeImage.header image) == actions.map (fun a => (a.name,4*a.entry))
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) = [("move_seed",508,44)] := inventory.2.2.1
example (file : CodeImage.File) (hit : load file = known) :
    CodeFlow.fetch (CodeImage.text file) 508 = 0x6000002c :=
  (fetched file 508 0x6000002c (by rw [hit]; exact inventory.2.2.2)).2
def changed := load (edits.foldl flipWord image)
#guard edits.all fun pc => changed.fetch pc != known.fetch pc
#guard decide (load (flipWord image 0) = known)
#guard [0,1006].all fun pc => (known.fetch pc).isNone
def sites (inst : CodeFlow.Inst) := (List.range 1006).filter fun pc =>
  decide (CodeFlow.decode pc (CodeFlow.fetch (CodeImage.text image) pc) = inst)
#guard sites (.call 466) == [639,666]
#guard sites (.call 1) == [826,1004]
#guard sites (.host 0x2c) == [508]
#guard sites (.host 0xa9) == [685,867]
""", ROOT / "formal")

    def test_source_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        init, = re.findall(r"hajimari\(([^)]*)\)", SOURCE)
        rows.append(("init", "hajimari", init, "initializer"))
        self.assertCountEqual([name for _, name, _, _ in rows], PUBLIC)
        entries = []
        tags = {"int": 0, "quantity": 2, "bool": 3, "Json": 5, "AccountId": 7,
                "AssetDefinitionId": 8, "bytes": 13}
        for kind, name, parameters, role in rows:
            args = [tags[arg.split()[0]] for arg in parameters.split(",") if arg.strip()]
            self.assertEqual(args, next(args for pc, _, _, args, _ in SECTIONS if pc == PUBLIC[name]))
            grant = {"AssetOps": "assetOps", "Admin": "admin", "anyone": "anyone",
                     "initializer": "initializer"}[role]
            mutable = "true" if kind == "kotoage" else "false"
            entries.append(f'⟨"launchpad.liquidity_executor.{name}",{mutable},.{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_seed()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "#guard signatures good"]
        for pc, *_ in SECTIONS:
            lines.append(f"#guard !signatures {_seed(calls=_calls(wrong=pc))}")
        calls = _calls()
        lines.append(f"#guard !signatures {_seed(calls=calls + [calls[8]])}")
        lines.append(f"#guard !signatures {_seed(calls=calls[:-1])}")
        calls[6] = _signature(466, 64, [7, 8, 7, 2], bytes([6]))
        lines.append(f"#guard !signatures {_seed(calls=calls)}")
        check_bundle("\n".join(lines) + """
open CodeSeedImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
def inverted := grants.map fun e => {e with mutable := !e.mutable}
#guard actions.all fun a =>
  let altered := grants.map fun e =>
    {e with role := if e.role = .anyone then .assetOps else .anyone}
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) && !decide (access inverted a) && !decide (access altered a)
#guard actions.map Action.mask == [0,0,0,0,0,0,17,16,0]
#guard actions.map Action.width == [1,8,1,5,1,1,1,1,1]
""", ROOT / "formal")

    def test_schemas_literals_and_shared_child(self):
        fields = []
        types = {"AccountId": (1, ".account"), "int": (13, ".integer"),
                 "AssetDefinitionId": (7, ".asset"), "quantity": (20, ".quantity")}
        for i, (value, name) in zip(INDICES, re.findall(r"state (\w+) (\w+);", SOURCE), strict=True):
            if name == "PoolContract":
                self.assertEqual(value, "bytes")
                continue
            schema, kind = types[value]
            fields.append(f'⟨{i},"{name}",none,{schema},{kind}⟩')
        self.assertEqual(len(fields), 13)
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_seed(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "#guard dataOK good", '#guard !dataOK {good with owner := "other"}']
        # Each pointer still has a valid checksum after substitution.
        for i, j in [(0, 9), (6, 8), (10, 11), (21, 22), (24, 18), (4, 0), (5, 1), (20, 13),
                     (31, 32), (32, 34), (34, 31), (27, 33), (33, 27), (19, 17)]:
            changed = list(slots)
            changed[i] = slots[j]
            lines.append(f"#guard !dataOK {_seed(changed)}")
        digest = artifact_hash(_pool()) ^ 1
        for i, ordinal in [(27, 5), (33, 1)]:
            changed = list(slots)
            changed[i] = _binding(digest, ordinal)
            lines.append(f"#guard !importsOK {_seed(changed)}")
        # Matching replacement hashes pass local shape checks only.
        changed = list(slots)
        changed[27], changed[33] = _binding(digest, 5), _binding(digest, 1)
        lines.append(f"def other : CodeImage.File := {_seed(changed)}")
        lines.append(f"def expected : Nat := {artifact_hash(_pool()):#x}")
        check_bundle("\n".join(lines) + """
#guard importsOK other && dataOK other
#guard [Target.seed,.account].all fun t =>
  !decide (CodeBinding.decode other t.binding = some ⟨expected,t.ordinal⟩)
def bad (i : Nat) := {good with raw := good.raw ^^^ (1 <<< (8 * CodeBinding.start good i))}
#guard fields.all fun a => !decide (typed (bad a.index) a)
#guard constants.all fun (i,v) => CodeBinding.scalar (bad i) i != some v
#guard numbers.all fun (i,v) => !decide (CodeQuoteLiterals.numeric (bad i) i v)
""", ROOT / "formal")

    def test_error_table_and_literal(self):
        table = _errors()
        self.assertEqual(len(table), 335)
        wrong = table.replace(_variant(b"PoolSeedFailed", 9), _variant(b"PoolSeedFailed", 8))
        renamed = table.replace(b"ZeroLiquidity", b"zeroLiquidity")
        self.assertNotEqual(table, wrong)
        slots = [0, 0, _pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_seed(slots)}",
                 "#guard declared good && decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _seed([0, 0, _pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
#guard !declared bad0 && declared bad1 && !declared bad2
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 2 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
