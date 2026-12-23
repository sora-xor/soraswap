# SPDX-License-Identifier: Apache-2.0
"""Conditional escrow image, callable metadata, bound fields and exact host traces."""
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
ARTIFACT = ROOT / "artifacts/baseline/escrow/conditional_escrow.to"
SOURCE = (ROOT / "contracts/escrow/conditional_escrow.ko").read_text()
PUBLIC = {"open_escrow": 1374, "accept_escrow": 1, "native_by_call_settle": 1305,
          "cancel_escrow": 590, "refund_expired": 1652, "escrow_config": 873,
          "escrow_state": 891, "main": 1227}
SECTIONS = [(1, 23, "accept"), (24, 420, "resolve"), (444, 146, "complete"),
            (590, 283, "cancel"), (873, 18, "config"), (891, 302, "state"),
            (1227, 9, "main"), (1236, 69, "move"), (1305, 69, "trigger"),
            (1374, 278, "create"), (1652, 338, "refund")]
FIELDS = {7: "EscrowStatus", 11: "EscrowConditionCode", 12: "EscrowExpirySlot", 14: "EscrowTaker",
          16: "EscrowAmount", 19: "EscrowAcceptedSlot", 20: "EscrowAsset", 22: "EscrowContractId",
          26: "EscrowMaker", 28: "EscrowRefundedSlot"}
EVENT = {31: "trigger_event_json", 32: "escrow_id", 33: "condition_code"}
MODEL = """
import SoraSwap.CodeEscrowSpec
open SoraSwap CodeEscrowBlocks CodeEscrowABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeEscrowBlocks.lean").read_text()
    code = [0] * 1990
    for pc, size, name in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and not any(code[pc:pc + size])
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum EscrowError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 15
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"ConditionalEscrow::EscrowError")


def _table():
    slots = [0] * 38
    for i, code in [(6, 12), (8, 0), (15, 7), (17, 2), (21, 8)]:
        slots[i] = _tag(code)
    slots[10] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(0, 3), (1, 1), (2, -176), (3, 256), (4, 128), (5, 160), (23, 4),
                 (24, 176), (29, 6), (34, -144), (35, 136), (36, 144)]:
        slots[i] = n % (1 << 64)
    for i, n in [(9, 1), (13, 0), (18, 2), (27, 3), (37, 4)]:
        slots[i] = _number(n)
    slots[25] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in (FIELDS | EVENT).items():
        slots[i] = _path(name) if i == 22 else _pointer(_frame(NAME, _fields(name.encode())), 3)
    return slots


def _calls():
    unit, integer, qty = bytes([6]), bytes([5, 0]), bytes([5, 2])
    state = bytes([1, 6, 0, 0, 0]) + integer + qty + integer * 4
    return [_signature(1, 64, [6, 0], qty), _signature(24, 176, [6, 0, 3], qty),
            _signature(444, 64, [6], unit), _signature(590, 128, [6], qty),
            _signature(873, 32, [], bytes([5, 7])), _signature(891, 96, [6], state, 7),
            _signature(1227, 16, [], integer), _signature(1236, 80, [7, 7, 8, 2], unit),
            _signature(1305, 80, [], qty), _signature(1374, 144, [6, 7, 8, 2, 0, 0], unit),
            _signature(1652, 144, [6], qty)]


def _escrow(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(_errors() if declared is None else declared, b"a", b"b")
    body = _fields(_fields(b"ConditionalEscrow"), b"k", ABI, bytes(8), b"x", b"y", bytes(8),
                   bytes(8), entries, _vector(*(_calls() if calls is None else calls)),
                   bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "escrow.conditional_escrow")


class EscrowImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained ConditionalEscrow image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        # The initializer occupies the unmodeled gap between the state view and main.
        roots = PUBLIC | {"hajimari": 1193}
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in roots.items()])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 1955)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"escrow.conditional_escrow",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def escrow : CodeImage.File := {image}\n" + """
#guard decide (load escrow = known)
#guard signatures escrow && dataOK escrow && decide (errorLiteral escrow)
""", ROOT / "formal")

    def test_edges_and_payment_word(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)] + [1290]
        check_bundle(MODEL + f"def escrow : CodeImage.File := {_escrow(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load escrow = known := by decide +kernel
example : (CodeImage.text escrow).size = 1990 ∧
    (known.sections.flatMap Prod.snd).length = 1955 := by decide +kernel
example : CodeHeader.entries (CodeImage.header escrow) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [1,1,1,1,1,0,0,0] ∧
    actions.map Action.width = [1,1,1,1,1,1,6,1] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_asset_if_needed",1290,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text escrow) 1290 = 0x6000002c :=
  (fetched escrow 1290 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,1193,1226,1990].all (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {escrow with raw := escrow.raw ^^^ (1 <<< (8*escrow.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 1193) = known)
#guard signatures escrow && dataOK escrow && decide (errorLiteral escrow)
""", ROOT / "formal")

    def test_host_paths_and_transfer_direction(self):
        check_bundle(MODEL + f"def escrow : CodeImage.File := {_escrow(_table(), _words())}\n" + """
open CodeEscrowMachine CodeEscrowSpec
example : paths.length = 74 ∧ paths.Nodup := by decide +kernel
#guard paths.all fun p => interpret escrow p == some (spec p)
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
def effects : Event → Bool
  | .write .. | .payment .. => true
  | _ => false
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _,log⟩ =>
    table == 10 && log.getLast? == some (.publish (.lit 10)) && (payments p).isEmpty
  | some ⟨.returned cells,log⟩ =>
    cells.length == p.action.width && ((log.any effects) == (p.action.mask != 0))
  | none => false
#guard payments (.create (.paid false)) ==
  [.payment 1290 44 [.authority,.field 22,.asset,.qty,.raw 0]]
#guard [false,true].all fun byEvent =>
  payments (.take byEvent (.transfer true .paid)) ==
    [.payment 1290 44 [.field 22,.field 14,.field 20,.field 16,.raw 0]]
#guard [.cancel (.transfer .paid),.refund (.transfer .paid)].all fun p =>
  payments p == [.payment 1290 44 [.field 22,.field 26,.field 20,.field 16,.raw 0]]
#guard (execute known (.invalid false)).map Result.final == some (.aborted 10 14)
#guard (execute known (.wrong true)).map Result.final == some (.aborted 10 10)
#guard (execute known (.refund .live)).map Result.final == some (.aborted 10 13)
#guard (execute known (.state true)).map Result.final ==
  some (.returned [.lit 9,.field 16,.field 12,.field 11,.field 7,.calc 0x10105 (.field 19) (.field 28)])
""", ROOT / "formal")

    def test_caller_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertCountEqual([(kind, name, " ".join(args.split()).rstrip(","), role)
                               for kind, name, args, role in rows], [
            ("kotoage", "open_escrow", "Name escrow_id, AccountId taker, AssetDefinitionId asset, "
             "quantity amount, int expiry_slot, int condition_code", "AssetOps"),
            ("kotoage", "accept_escrow", "Name escrow_id, int condition_code", "AssetOps"),
            ("kotoage", "native_by_call_settle", "", "AssetOps"),
            ("kotoage", "cancel_escrow", "Name escrow_id", "AssetOps"),
            ("kotoage", "refund_expired", "Name escrow_id", "AssetOps"),
            ("view", "escrow_state", "Name escrow_id", "anyone"),
            ("view", "escrow_config", "", "anyone"),
            ("view", "main", "", "anyone"),
        ])
        entries = []
        for kind, name, _, role in rows:
            grant = "true,.assetOps" if kind == "kotoage" else "false,.anyone"
            entries.append(f'⟨"escrow.conditional_escrow.{name}",{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_escrow()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        unit, qty = bytes([6]), bytes([5, 2])
        for i, replacement in enumerate([
            _signature(1, 64, [6, 2], qty), _signature(24, 176, [6, 0, 0], qty),
            _signature(444, 48, [6], unit), _signature(591, 128, [6], qty),
            _signature(873, 32, [], bytes([5, 8])), _signature(891, 96, [6], qty),
            _signature(1227, 16, [], qty), _signature(1236, 80, [7, 7, 8, 0], unit),
            _signature(1305, 80, [6], qty), _signature(1374, 144, [6, 7, 8, 2, 0], unit),
            _signature(1652, 144, [7], qty),
        ]):
            changed = list(calls)
            changed[i] = replacement
            lines.append(f"#guard !signatures {_escrow(calls=changed)}")
        lines.append(f"#guard !signatures {_escrow(calls=calls + [calls[8]])}")
        lines.append(f"#guard !signatures {_escrow(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeEscrowImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
#guard actions.all fun a =>
  let other := if a.mask = 0 then AssetAccess.Role.assetOps else .anyone
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) &&
    !decide (access [⟨owner ++ "." ++ a.name,a.mask != 0,other,.none⟩] a) &&
    !decide (access [⟨owner ++ "." ++ a.name,a.mask == 0,
      if a.mask = 0 then .anyone else .assetOps,.none⟩] a)
""", ROOT / "formal")

    def test_typed_fields_events_and_literals(self):
        self.assertIn("context::trigger_event()", SOURCE)
        for name in ("condition_code", "escrow_id"):
            self.assertIn(f'Name::parse("{name}")', SOURCE)
        fields = []
        kinds = {"AccountId": (15, ".account"), "int": (8, ".integer"),
                 "AssetDefinitionId": (21, ".asset"), "quantity": (17, ".quantity")}
        for i, name in FIELDS.items():
            if i == 22:
                value, = re.findall(rf"state (\w+) {name};", SOURCE)
                key = "none"
            else:
                value, = re.findall(rf"state StateMap<Name, (\w+)> {name};", SOURCE)
                key = "some 6"
            schema, kind = kinds[value]
            fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_escrow(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "example : fields.length = 10 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild valid literal envelopes with mismatched schema, field, event or constant.
        for i in range(len(slots)):
            if i in (10, 30):
                continue
            changed = list(slots)
            if i in (6, 8, 15, 17, 21):
                changed[i] = _tag(7 if i != 15 else 8)
            elif i in FIELDS:
                changed[i] = slots[26 if i != 26 else 14]
            elif i in EVENT:
                changed[i] = slots[32 if i != 32 else 33]
            elif i in (9, 13, 18, 25, 27, 37):
                changed[i] = slots[13 if i != 13 else 25]
            else:
                changed[i] += 1
            lines.append(f"#guard !dataOK {_escrow(changed)}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_literal_and_declaration(self):
        table = _errors()
        self.assertEqual(len(table), 377)
        wrong = table.replace(_variant(b"InvalidTriggerPayload", 14), _variant(b"InvalidTriggerPayload", 13))
        renamed = table.replace(b"ConditionMismatch", b"conditionMismatch")
        self.assertNotEqual(table, wrong)
        slots = [0] * 10 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_escrow(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _escrow([0] * 10 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 10 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
