# SPDX-License-Identifier: Apache-2.0
"""Check the cover entry table, callable signatures, storage literals and transfer words."""
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _tag
from test_code_binding import PATH, _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_move_image import ERROR, QUANTITY, _error, _variant
from test_code_plan_image import _number
from test_code_pool_inverse import _signature
from test_code_route_record import NAME, _image, _vector
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/baseline/cover/policy_manager.to"
# The retained source of this retired image. See formal/baseline/README.md.
SOURCE = (ROOT / "formal/baseline/policy_manager.ko").read_text()
PUBLIC = {
    "automation_state": 78, "configure_oracle_authority": 511, "configure_oracle_stale_slots": 605,
    "configure_product_terms": 679, "configure_trigger_lifecycle": 889, "enter_withdrawal_only": 1054,
    "exit_withdrawal_only": 1119, "expire_policy": 1146, "fund_reserve": 1252, "hajimari": 1299,
    "heartbeat": 1754, "live_policy_count": 1876, "main": 1894, "manager_config": 1912,
    "native_lifecycle_tick": 2069, "next_policy_id": 2507, "policy_claim_window": 2808,
    "policy_observation": 3193, "policy_schedule": 3390, "policy_state": 3631,
    "product_terms": 4190, "push_claim": 4271, "record_observation": 4419, "register_policy": 5507,
    "reserve_state": 6614, "route_claim": 6761, "sync_automation": 6971,
    "trigger_lifecycle_state": 7113, "withdraw_surplus": 7185,
}
# Word offset, block, stack bytes, argument tags and return tags. Unit returns use no scalar tag.
SECTIONS = [
    (1, "ownerCheck", 48, [], []), (43, "existsCheck", 48, [0], []),
    (78, "automation", 80, [], [0]*7), (150, "close", 96, [0, 0], []),
    (511, "configureOracle", 80, [7], []), (605, "stale", 80, [0], []),
    (679, "termsSetup", 128, [0]*5 + [2, 0], []), (889, "lifecycleSetup", 96, [0]*3, []),
    (1018, "balance", 48, [], [2]), (1054, "enter", 48, [], []), (1119, "exitOnly", 48, [], []),
    (1146, "expire", 96, [0], []), (1252, "fund", 96, [2], []),
    (1299, "initCover", 96, [8, 7, 7, 7, 0, 0], []), (1754, "heartbeat", 64, [0, 0], []),
    (1876, "count", 32, [], [0]), (1894, "main", 32, [], [0]),
    (1912, "config", 96, [], [8, 7, 7] + [0]*6), (2002, "move", 64, [7, 7, 2], []),
    (2069, "tick", 192, [], []), (2507, "nextId", 32, [], [0]), (2525, "pay", 128, [0], [2]),
    (2808, "window", 80, [0], [0, 0]), (2894, "expirable", 80, [0, 0], [3]),
    (3193, "observation", 96, [0], [1, 0, 0, 0]), (3390, "schedule", 112, [0], [0]*5),
    (3631, "state", 144, [0], [0, 1, 1, 2, 0, 0, 2, 2, 0, 0, 0, 2]),
    (4190, "terms", 96, [], [0]*6 + [2, 0]), (4271, "push", 96, [0], [2]),
    (4419, "record", 176, [0, 1, 0, 0, 0], []),
    (5507, "register", 176, [1, 1, 2, 0, 0, 0, 2, 2], [0]),
    (6614, "reserve", 80, [], [2]*5), (6690, "reset", 48, [0], []),
    (6761, "route", 112, [0], [2]), (6971, "sync", 112, [7, 0, 0, 0, 0], []),
    (7113, "lifecycle", 80, [], [0]*7), (7185, "withdraw", 96, [7, 2], []),
]
# Literal positions in source declaration order, including both live index maps.
INDICES = [6, 0, 26, 27, 46, 12, 25, 51, 28, 16, 52, 53, 37, 30, 31, 32, 33, 34, 35, 36,
           54, 7, 8, 9, 10, 11, 41, 42, 43, 44, 55, 56, 57, 58, 18, 20, 17, 5, 90, 91, 14, 75,
           85, 92, 93, 94, 22, 74, 86, 81, 95, 76, 77, 78, 80, 70, 72]
TAGS = {1: 7, 4: 0, 15: 2, 47: 8, 79: 1}
MODEL = """
import SoraSwap.CodeCoverImage
open SoraSwap CodeCoverBlocks CodeCoverABI
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeCoverBlocks.lean").read_text()
    code = [0]
    for pc, name, *_ in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        assert len(code) == pc
        code.extend(int(word, 16) for word in body.split(","))
    assert len(code) == 7266
    return code


def _errors():
    enum, = re.findall(r"error enum PolicyManagerError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 45
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"PolicyManager::PolicyManagerError")


def _fields_by_index():
    rows = re.findall(r"state (StateMap<int, )?(\w+)>? (\w+);", SOURCE)
    return zip(INDICES, rows, strict=True)


def _table():
    slots = [None] * 106
    for i, code in TAGS.items():
        slots[i] = _tag(code)
    for i, (key, _, name) in _fields_by_index():
        slots[i] = _pointer(_frame(NAME if key else PATH, _fields(name.encode())), 3 if key else 9)
    for i, n in [(3, 1), (13, 7), (24, 0), (38, 128), (48, 2), (50, 3), (59, 9), (60, -192),
                 (61, 136), (62, 144), (63, 280), (64, 152), (65, 288), (66, 160), (67, 176),
                 (68, 304), (69, 192), (82, 4), (87, 5), (88, -144), (89, 256), (96, 12),
                 (97, 8), (98, -176), (99, 168), (102, 296), (103, 264), (104, 272)]:
        slots[i] = n % (1 << 64)
    for i, n in [(19, 1), (21, 0), (29, 2), (39, 10000), (40, 64), (49, 4), (71, 3), (73, 7200),
                 (83, 0), (84, -1), (100, 10000), (101, 1), (105, 28)]:
        slots[i] = _number(n, decimal=i in (83, 100, 101))
    slots[2] = _pointer(_frame(ERROR, _errors()))
    slots[23] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    slots[45] = _pointer(_frame(NAME, _fields(b"soraswap_cover_lifecycle_tick")), 3)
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


def _cover(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(b"a", b"b", _errors() if declared is None else declared)
    body = _fields(_fields(b"PolicyManager"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   entries, _vector(*(_calls() if calls is None else calls)), bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "cover.policy_manager")


class CoverImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverImage")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PolicyManager image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in PUBLIC.items()])
        code = _words()
        for pc, name, *_ in SECTIONS:
            with self.subTest(section=name):
                end = next((i for i, *_ in SECTIONS if i > pc), len(code))
                self.assertEqual(unpack_from(f"<{end-pc}I", raw, offset + pc * 4), tuple(code[pc:end]))
        image = f'⟨"cover.policy_manager",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def cover : CodeImage.File := {image}\n" + """
#guard decide (load cover = known)
#guard signatures cover && dataOK cover && decide (errorLiteral cover)
def bad : CodeImage.File := {cover with raw := cover.raw ^^^ (1 <<< (8*cover.offset+32*2055))}
#guard decide (load bad ≠ known)
#guard !decide (errorLiteral {cover with raw := cover.raw ^^^ (1 <<< (8*CodeBinding.body cover 2))})
""", ROOT / "formal")

    def test_sections_transfer_and_helper_calls(self):
        pcs = [pc for pc, *_ in SECTIONS]
        edits = pcs + [pc - 1 for pc in pcs[1:]] + [7265, 1286, 2055, 2709, 4385, 5979, 6925, 7252]
        check_bundle(MODEL + f"def cover : CodeImage.File := {_cover(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
#guard decide (load cover = known)
#guard (CodeImage.text cover).size == 7266 && (known.sections.flatMap Prod.snd).length == 7265
#guard CodeHeader.entries (CodeImage.header cover) == actions.map (fun a => (a.name,4*a.entry))
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) = [("move_asset",2055,44)] := inventory.2.2.1
example (file : CodeImage.File) (hit : load file = known) :
    CodeFlow.fetch (CodeImage.text file) 2055 = 0x6000002c :=
  (fetched file 2055 0x6000002c (by rw [hit]; exact inventory.2.2.2)).2
def flipWord (f : CodeImage.File) (pc : Nat) := {f with raw := f.raw ^^^ (1 <<< (8*f.offset+32*pc))}
def changed := load (edits.foldl flipWord cover)
#guard edits.all fun pc => changed.fetch pc != known.fetch pc
#guard decide (load (flipWord cover 0) = known)
#guard decide (load (flipWord cover 2709) ≠ known)
#guard [0,7266].all fun pc => (known.fetch pc).isNone
#guard signatures cover && dataOK cover && decide (errorLiteral cover)
def callers (target : Nat) := (List.range 7266).filter fun pc =>
  decide (CodeFlow.decode pc (CodeFlow.fetch (CodeImage.text cover) pc) = .call target)
#guard callers 2002 == [1286,2709,5979,7252]
#guard callers 2525 == [4385,6925]
#guard callers 150 == [1228,2316,2717]
""", ROOT / "formal")

    def test_source_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        init, = re.findall(r"hajimari\(([^)]*)\)", SOURCE)
        rows.append(("init", "hajimari", init, "initializer"))
        self.assertCountEqual([name for _, name, _, _ in rows], PUBLIC)
        entries = []
        tags = {"int": 0, "decimal": 1, "quantity": 2, "AccountId": 7, "AssetDefinitionId": 8}
        for kind, name, parameters, role in rows:
            args = [tags[arg.split()[0]] for arg in parameters.split(",") if arg.strip()]
            self.assertEqual(args, next(args for pc, _, _, args, _ in SECTIONS if pc == PUBLIC[name]))
            grant = {"AssetOps": "assetOps", "Entry": "entry", "Admin": "admin",
                     "anyone": "anyone", "initializer": "initializer"}[role]
            mutable = "true" if kind == "kotoage" else "false"
            entries.append(f'⟨"cover.policy_manager.{name}",{mutable},.{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_cover()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "#guard signatures good"]
        for pc, *_ in SECTIONS:
            lines.append(f"#guard !signatures {_cover(calls=_calls(wrong=pc))}")
        calls = _calls()
        lines.append(f"#guard !signatures {_cover(calls=calls + [calls[18]])}")
        lines.append(f"#guard !signatures {_cover(calls=calls[:-1])}")
        calls[18] = _signature(2002, 64, [7, 2, 7], bytes([6]))
        lines.append(f"#guard !signatures {_cover(calls=calls)}")
        check_bundle("\n".join(lines) + """
open CodeCoverImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
def inverted := grants.map fun e => {e with mutable := !e.mutable}
#guard actions.all fun a =>
  let altered := grants.map fun e =>
    {e with role := if e.role = .anyone then .assetOps else .anyone}
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) && !decide (access inverted a) && !decide (access altered a)
#guard (actions.filter fun a => a.mask != 0) == [.fund,.push,.register,.route,.withdraw]
#guard actions.map Action.width == [7,1,1,1,1,1,1,1,1,1,1,1,1,9,1,1,2,4,5,12,8,1,1,1,5,1,1,7,1]
""", ROOT / "formal")

    def test_storage_schemas_and_literals(self):
        fields = []
        types = {"AccountId": (1, ".account"), "int": (4, ".integer"), "decimal": (79, ".decimal"),
                 "AssetDefinitionId": (47, ".asset"), "quantity": (15, ".quantity")}
        for i, (keyed, value, name) in _fields_by_index():
            schema, kind = types[value]
            key = "some 4" if keyed else "none"
            fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
        self.assertEqual(len(fields), 57)
        self.assertIn("const int CLAIM_WINDOW_SLOTS = 7200;", SOURCE)
        self.assertIn("trigger soraswap_cover_lifecycle_tick -> native_lifecycle_tick", SOURCE)
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_cover(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "#guard dataOK good", '#guard !dataOK {good with owner := "other"}']
        # Keep the pointer checksums valid on semantic substitutions.
        for i, j in [(5, 17), (20, 17), (70, 14), (73, 40), (46, 27), (4, 15), (79, 4),
                     (45, 17), (100, 39), (83, 23), (105, 21)]:
            changed = list(slots)
            changed[i] = slots[j]
            lines.append(f"#guard !dataOK {_cover(changed)}")
        check_bundle("\n".join(lines) + """
def bad (i : Nat) :=
  {good with raw := good.raw ^^^ (1 <<< (8 * CodeBinding.start good i))}
#guard fields.all fun a => !decide (typed (bad a.index) a)
#guard constants.all fun (i,v) => CodeBinding.scalar (bad i) i != some v
#guard numbers.all fun (i,v) => !decide (CodeQuoteLiterals.numeric (bad i) i v)
""", ROOT / "formal")

    def test_error_table_and_literal(self):
        table = _errors()
        self.assertEqual(len(table), 1160)
        wrong = table.replace(_variant(b"ClaimWindowOpen", 45), _variant(b"ClaimWindowOpen", 44))
        renamed = table.replace(b"SelfTransfer", b"selfTransfer")
        self.assertNotEqual(table, wrong)
        slots = [0, 0, _pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_cover(slots)}",
                 "#guard declared good && decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _cover([0, 0, _pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
#guard !declared bad0 && declared bad1 && !declared bad2
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 2 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
