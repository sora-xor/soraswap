# SPDX-License-Identifier: Apache-2.0
"""IntentSettlementRouter image, callable metadata, constants and state layout."""
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _path, _tag
from test_code_binding import _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_move_image import ERROR, QUANTITY, _error, _variant
from test_code_plan_image import _number
from test_code_pool_inverse import _signature
from test_code_route_record import NAME, _image, _vector
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/baseline/intents/settlement_router.to"
SOURCE = (ROOT / "contracts/intents/settlement_router.ko").read_text()
PUBLIC = {"cancel_intent": 195, "fill_intent": 485, "hajimari": 1178, "intent_state": 1297,
          "main": 1705, "open_intent": 1783, "router_config": 2168}
SECTIONS = [(1, 159, "complete"), (160, 35, "existsOwner"), (195, 224, "cancel"),
            (419, 66, "scale"), (485, 693, "fill"), (1178, 52, "init"),
            (1230, 67, "ownerOf"), (1297, 408, "state"), (1705, 9, "main"),
            (1714, 69, "move"), (1783, 385, "create"), (2168, 27, "config")]
FIELDS = {2: "IntentInputAsset", 4: "IntentOutputAsset", 5: "IntentAmountIn", 6: "IntentMinOut",
          7: "IntentSolverFeeBps", 8: "IntentDeadlineSlot", 9: "IntentStatus", 10: "IntentOwner",
          15: "RouterCustodyAccount", 35: "RouterFeeAccount", 37: "IntentSolver",
          38: "IntentAmountOut", 39: "IntentSolverFee", 40: "IntentFillSlot", 42: "IntentNonce"}
MODEL = """
import SoraSwap.CodeIntentSpec
open SoraSwap CodeIntentBlocks CodeIntentABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeIntentBlocks.lean").read_text()
    code = [0] * 2195
    for pc, size, name in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and not any(code[pc:pc + size])
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum IntentError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 16
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"IntentSettlementRouter::IntentError")


def _table():
    slots = [0] * 48
    for i, code in [(1, 12), (11, 0), (13, 2), (14, 8), (16, 7)]:
        slots[i] = _tag(code)
    slots[3] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(0, 1), (17, 4), (23, -208), (24, 128), (25, 136), (26, 144), (27, 288),
                 (28, 160), (29, 192), (30, 280), (31, 152), (32, 320), (33, 2), (41, 208),
                 (43, 10), (44, -176), (45, 256), (46, 176)]:
        slots[i] = n % (1 << 64)
    for i, n in [(12, 1), (18, 3), (19, 0), (21, 1), (22, 28), (34, 10000), (36, 2), (47, 10000)]:
        slots[i] = _number(n, decimal=i in (21, 34))
    slots[20] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in FIELDS.items():
        slots[i] = _path(name) if i in (15, 35) else _pointer(_frame(NAME, _fields(name.encode())), 3)
    return slots


def _calls():
    unit, integer, qty, account = bytes([6]), bytes([5, 0]), bytes([5, 2]), bytes([5, 7])
    state = bytes([1, 10, 0, 0, 0]) + integer * 2 + qty * 2 + integer * 4 + qty * 2
    config = bytes([1, 2, 0, 0, 0]) + account * 2
    return [_signature(1, 80, [6], unit), _signature(160, 48, [6], unit),
            _signature(195, 112, [6], unit), _signature(419, 64, [8, 2], integer),
            _signature(485, 208, [6, 2], unit), _signature(1178, 64, [7, 7], unit),
            _signature(1230, 80, [6], account), _signature(1297, 128, [6], state, 11),
            _signature(1705, 16, [], integer), _signature(1714, 80, [7, 7, 8, 2], unit),
            _signature(1783, 176, [6, 8, 8, 2, 2, 0, 0, 0], unit),
            _signature(2168, 48, [], config, 3)]


def _intent(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(_errors() if declared is None else declared, b"a", b"b")
    body = _fields(_fields(b"IntentSettlementRouter"), b"k", ABI, bytes(8), b"x", b"y", bytes(8),
                   bytes(8), entries, _vector(*(_calls() if calls is None else calls)),
                   bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "intents.settlement_router")


class IntentImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained IntentSettlementRouter image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        roots = PUBLIC
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in roots.items()])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 2194)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"intents.settlement_router",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def intent : CodeImage.File := {image}\n" + """
#guard decide (load intent = known)
#guard signatures intent && dataOK intent && decide (errorLiteral intent)
""", ROOT / "formal")

    def test_edges_and_payment_word(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)] + [1768]
        check_bundle(MODEL + f"def intent : CodeImage.File := {_intent(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load intent = known := by decide +kernel
example : (CodeImage.text intent).size = 2195 ∧
    (known.sections.flatMap Prod.snd).length = 2194 := by decide +kernel
example : CodeHeader.entries (CodeImage.header intent) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [1,1,0,0,0,1,0] ∧
    actions.map Action.width = [1,1,1,10,1,1,2] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_asset",1768,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text intent) 1768 = 0x6000002c :=
  (fetched intent 1768 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,2195].all (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {intent with raw := intent.raw ^^^ (1 <<< (8*intent.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 0) = known)
#guard signatures intent && dataOK intent && decide (errorLiteral intent)
""", ROOT / "formal")

    def test_exhaustive_host_paths_and_ordered_payments(self):
        check_bundle(MODEL + f"def intent : CodeImage.File := {_intent(_table(), _words())}\n" + """
open CodeIntentMachine CodeIntentSpec
example : paths.length = 129 ∧ paths.Nodup := by decide +kernel
#guard paths.all fun p => interpret intent p == some (spec p)
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
def writes : Event → Bool
  | .write .. => true
  | _ => false
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _,log⟩ =>
    table == 3 && log.getLast? == some (.publish (.lit 3)) && !(log.any writes)
  | some ⟨.returned cells,log⟩ =>
    cells.length == p.action.width && (log.any writes == (p.action.mask != 0 || p.action == .init))
  | none => false
#guard payments (.create (.deposit false false)) ==
  [.payment 1768 44 [.authority,.field 15,.input,.qty,.raw 0]]
#guard payments (.cancel (.transfer .paid)) ==
  [.payment 1768 44 [.field 15,.authority,.field 2,.field 5,.raw 0]]
#guard [true,false].all fun d => [true,false].all fun e =>
  payments (.fill (.settle d e .paid true .paid)) ==
    [.payment 1768 44 [.authority,.field 10,.field 4,.amountOut,.raw 0],
     .payment 1768 44 [.field 15,.authority,.field 2,net d,.raw 0],
     .payment 1768 44 [.field 15,.field 35,.field 2,fee d,.raw 0]] &&
  payments (.fill (.settle d e .same false .paid)) ==
    [.payment 1768 44 [.field 15,.field 35,.field 2,fee d,.raw 0]] &&
  payments (.fill (.settle d e .same true .zero)) ==
    [.payment 1768 44 [.field 15,.authority,.field 2,net d,.raw 0]]
#guard (execute known (.fill .missing)).map Result.final == some (.aborted 3 15)
#guard (execute known (.fill (.badOutput false true))).map Result.final == some (.aborted 3 14)
#guard (execute known (.fill (.settle true true .paid true .self))).map Result.final ==
  some (.aborted 3 16)
""", ROOT / "formal")

    def test_caller_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertCountEqual([(kind, name, " ".join(args.split()).rstrip(","), role)
                               for kind, name, args, role in rows], [
            ("kotoage", "open_intent", "Name intent_id, AssetDefinitionId input_asset, "
             "AssetDefinitionId output_asset, quantity amount_in, quantity min_out, "
             "int solver_fee_bps, int deadline_slot, int nonce", "AssetOps"),
            ("kotoage", "fill_intent", "Name intent_id, quantity amount_out", "AssetOps"),
            ("kotoage", "cancel_intent", "Name intent_id", "AssetOps"),
            ("view", "intent_state", "Name intent_id", "anyone"),
            ("view", "router_config", "", "anyone"),
            ("view", "main", "", "anyone"),
        ])
        self.assertIn("hajimari(AccountId custody_account, AccountId fee_account)", SOURCE)
        entries = ['⟨"intents.settlement_router.hajimari",false,.initializer,.none⟩']
        for kind, name, _, role in rows:
            grant = "true,.assetOps" if kind == "kotoage" else "false,.anyone"
            entries.append(f'⟨"intents.settlement_router.{name}",{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_intent()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        unit, qty = bytes([6]), bytes([5, 2])
        for i, replacement in enumerate([
            _signature(1, 80, [2], unit), _signature(160, 64, [6], unit),
            _signature(196, 112, [6], unit), _signature(419, 64, [8, 2], qty),
            _signature(485, 208, [6, 0], unit), _signature(1178, 64, [7], unit),
            _signature(1230, 80, [6], qty), _signature(1297, 128, [6], qty),
            _signature(1705, 16, [], unit), _signature(1714, 80, [7, 7, 8, 0], unit),
            _signature(1783, 176, [6, 8, 8, 2, 2, 0, 0], unit), _signature(2168, 48, [], qty),
        ]):
            changed = list(calls)
            changed[i] = replacement
            lines.append(f"#guard !signatures {_intent(calls=changed)}")
        lines.append(f"#guard !signatures {_intent(calls=calls + [calls[8]])}")
        lines.append(f"#guard !signatures {_intent(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeIntentImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
#guard actions.all fun a =>
  let other := if a.mask = 0 then AssetAccess.Role.assetOps else .anyone
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) &&
    !decide (access [⟨owner ++ "." ++ a.name,a.mask != 0,other,.none⟩] a) &&
    !decide (access [⟨owner ++ "." ++ a.name,a.mask == 0,
      if a.mask = 0 then .anyone else .assetOps,.none⟩] a)
""", ROOT / "formal")

    def test_typed_fields_and_literals(self):
        fields = []
        kinds = {"AccountId": (16, ".account"), "int": (11, ".integer"),
                 "AssetDefinitionId": (14, ".asset"), "quantity": (13, ".quantity")}
        for i, name in FIELDS.items():
            if i in (15, 35):
                value, = re.findall(rf"state (\w+) {name};", SOURCE)
                key = "none"
            else:
                value, = re.findall(rf"state StateMap<Name, (\w+)> {name};", SOURCE)
                key = "some 1"
            schema, kind = kinds[value]
            fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_intent(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "example : fields.length = 15 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild valid literal envelopes with mismatched schema, field or constant.
        for i in range(len(slots)):
            if i == 3:
                continue
            changed = list(slots)
            if i in (1, 11, 13, 14, 16):
                changed[i] = _tag(7 if i != 16 else 8)
            elif i in FIELDS:
                changed[i] = slots[10 if i != 10 else 37]
            elif i in (12, 18, 19, 20, 21, 22, 34, 36, 47):
                changed[i] = slots[19 if i != 19 else 20]
            else:
                changed[i] += 1
            lines.append(f"#guard !dataOK {_intent(changed)}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_literal_and_declaration(self):
        table = _errors()
        self.assertEqual(len(table), 428)
        wrong = table.replace(_variant(b"InvalidAssetPrecision", 14), _variant(b"InvalidAssetPrecision", 13))
        renamed = table.replace(b"IntentIncomplete", b"intentIncomplete")
        self.assertNotEqual(table, wrong)
        slots = [0] * 3 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_intent(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _intent([0] * 3 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 3 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
