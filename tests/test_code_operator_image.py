# SPDX-License-Identifier: Apache-2.0
"""OperatorRegistry image, callable metadata, constants and state layout."""
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _tag
from test_code_binding import _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_move_image import ERROR, QUANTITY, _error, _variant
from test_code_plan_image import _number
from test_code_pool_inverse import _signature
from test_code_route_record import NAME, _image, _vector
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/baseline/operators/registry.to"
SOURCE = (ROOT / "contracts/operators/registry.ko").read_text()
PUBLIC = {"accrue_fees": 1, "bond": 374, "claim_fees": 733, "heartbeat": 1018, "main": 1305,
          "operator_state": 1378, "register_operator": 1675, "request_unbond": 1933,
          "set_unbond_delay": 2310, "unbond_state": 2436, "withdraw_bond": 2546}
SECTIONS = [(1, 251, "accrue"), (252, 35, "existsCheck"), (287, 87, "ownerCheck"),
            (374, 359, "bond"), (733, 285, "claim"), (1018, 287, "heartbeat"),
            (1305, 9, "main"), (1314, 64, "move"), (1378, 297, "state"),
            (1675, 258, "register"), (1933, 377, "request"), (2310, 58, "delay"),
            (2368, 9, "delayKey"), (2377, 59, "slots"), (2436, 110, "unbond"),
            (2546, 268, "withdraw")]
FIELDS = {12: "OperatorOwner", 13: "OperatorBondAsset", 14: "OperatorBondVault",
          4: "OperatorFeeAsset", 6: "OperatorFeeVault", 16: "OperatorMinBond",
          15: "OperatorBonded", 20: "OperatorHealthBps", 25: "OperatorLastHeartbeatSlot",
          9: "OperatorFeesAccrued", 17: "OperatorJailed", 29: "OperatorUnbonding",
          31: "OperatorUnbondReleaseSlot", 34: "RegistrySetting"}
MODEL = """
import SoraSwap.CodeOperatorSpec
open SoraSwap CodeOperatorBlocks CodeOperatorABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeOperatorBlocks.lean").read_text()
    code = [0] * 2814
    for pc, size, name in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and not any(code[pc:pc + size])
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum OperatorError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 20
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"OperatorRegistry::OperatorError")


def _delay_key(name):
    # KRV1 record header followed by its single embedded Name literal.
    record = bytes.fromhex("1874b9c5a52de43e37b44335a3c97d3b")
    key = bytes.fromhex("8d000000000000004b525631edc9e57d252c5de2e018946d0954e0d5db315595"
                        "be901003a67074390c3688cb01000262000000")
    return _pointer(_frame(record, key + name, 0))


def _table():
    slots = [0] * 43
    for i, code in [(3, 12), (5, 8), (7, 7), (10, 2), (19, 0), (21, 1)]:
        slots[i] = _tag(code)
    slots[2] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(0, 1), (8, 4), (11, 128), (27, 7), (30, 0), (38, 3), (39, -160),
                 (40, 144), (41, 256), (42, 160)]:
        slots[i] = n % (1 << 64)
    for i, n in [(18, 0), (22, 5000), (23, 0), (24, 1), (26, 10000), (28, 1), (32, 28),
                 (35, 1000000), (37, 7200)]:
        slots[i] = _number(n, decimal=i in (22, 23, 26, 28))
    slots[1] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in FIELDS.items():
        slots[i] = _pointer(_frame(NAME, _fields(name.encode())), 3)
    slots[36] = _pointer(_frame(NAME, _fields(b"unbond_delay_slots")), 3)
    slots[33] = _delay_key(slots[36])
    return slots


def _calls():
    unit, integer, decimal, qty, name = bytes([6]), bytes([5, 0]), bytes([5, 1]), bytes([5, 2]), bytes([5, 6])
    state = bytes([1, 7, 0, 0, 0]) + integer + qty * 2 + decimal + integer + qty + integer
    unbond = bytes([1, 3, 0, 0, 0]) + qty + integer * 2
    return [_signature(1, 128, [6, 2], unit), _signature(252, 48, [6], unit),
            _signature(287, 96, [6], unit), _signature(374, 128, [6, 2], unit),
            _signature(733, 112, [6], qty), _signature(1018, 112, [6, 0, 1], unit),
            _signature(1305, 16, [], integer), _signature(1314, 80, [7, 7, 8, 2], unit),
            _signature(1378, 96, [6], state, 8), _signature(1675, 112, [6, 7, 8, 7, 8, 7, 2], unit),
            _signature(1933, 128, [6, 2], unit), _signature(2310, 80, [0], unit),
            _signature(2368, 16, [], name), _signature(2377, 64, [], integer),
            _signature(2436, 80, [6], unbond, 4), _signature(2546, 160, [6], qty)]


def _operator(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(b"a", b"b", _errors() if declared is None else declared)
    body = _fields(_fields(b"OperatorRegistry"), b"k", ABI, bytes(8), b"x", b"y", bytes(8),
                   bytes(8), entries, _vector(*(_calls() if calls is None else calls)),
                   bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "operators.registry")


def _retained():
    raw = ARTIFACT.read_bytes()
    _, offset, _ = parse(raw)
    return f'⟨"operators.registry",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'


class OperatorImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in PUBLIC.items()])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 2813)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"operators.registry",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def operator : CodeImage.File := {image}\n" + """
open CodeOperatorMachine CodeOperatorSpec
#guard paths.all fun p => interpret operator p == some (spec p)
#guard decide (load operator = known)
#guard signatures operator && dataOK operator && decide (errorLiteral operator)
""", ROOT / "formal")

    def test_edges_and_payment_word(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)] + [1363]
        check_bundle(MODEL + f"def operator : CodeImage.File := {_operator(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load operator = known := by decide +kernel
example : (CodeImage.text operator).size = 2814 ∧
    (known.sections.flatMap Prod.snd).length = 2813 := by decide +kernel
example : CodeHeader.entries (CodeImage.header operator) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [1,1,1,0,0,0,0,0,0,0,1] ∧
    actions.map Action.width = [1,1,1,1,1,7,1,1,1,3,1] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_asset",1363,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text operator) 1363 = 0x6000002c :=
  (fetched operator 1363 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,2814].all (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {operator with raw := operator.raw ^^^ (1 <<< (8*operator.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 0) = known)
#guard signatures operator && dataOK operator && decide (errorLiteral operator)
""", ROOT / "formal")

    def test_exhaustive_host_paths_and_ordered_payments(self):
        check_bundle(MODEL + f"def operator : CodeImage.File := {_operator(_table(), _words())}\n" + """
open CodeOperatorMachine CodeOperatorSpec
example : paths.length = 69 ∧ paths.Nodup := by decide +kernel
#guard paths.all fun p => interpret operator p == some (spec p)
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
def writes : Event → Bool
  | .write .. => true
  | _ => false
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _,log⟩ =>
    table == 2 && log.getLast? == some (.publish (.lit 2)) &&
      log.filter writes == (if p == .withdraw .self then [set 29 10 (.lit 1)] else [])
  | some ⟨.returned cells,log⟩ =>
    cells.length == p.action.width &&
      (log.any writes == decide (p.action ∉ [Action.main,.state,.unbond]))
  | none => false
#guard paths.all fun p => match p with
  | .accrue .paid =>
    payments p == [.payment 1363 44 [.authority,value 6,value 4,.qty,.raw 0]]
  | .claim .paid =>
    payments p == [.payment 1363 44 [value 6,.authority,value 4,value 9,.raw 0]]
  | .bond .small | .bond .sick | .bond .active =>
    payments p == [.payment 1363 44 [.authority,value 14,value 13,.qty,.raw 0]]
  | .withdraw .paid =>
    payments p == [.payment 1363 44 [value 14,.authority,value 13,value 29,.raw 0]]
  | _ => (payments p).isEmpty
#guard (execute known (.claim .wrong)).map Result.final == some (.aborted 2 2)
#guard (execute known (.claim .jailed)).map Result.final == some (.aborted 2 12)
#guard (execute known (.request .missing)).map Result.final == some (.aborted 2 6)
#guard (execute known (.request (.bad false))).map Result.final == some (.aborted 2 20)
#guard (execute known (.withdraw .self)).map Result.final == some (.aborted 2 19)
#guard (execute known (.withdraw .early)).map Result.final == some (.aborted 2 17)
#guard (execute known (.heartbeat .future)).map Result.final == some (.aborted 2 9)
""", ROOT / "formal")

    def test_caller_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertCountEqual([(kind, name, " ".join(args.split()).rstrip(","), role)
                               for kind, name, args, role in rows], [
            ("view", "main", "", "anyone"),
            ("kotoage", "register_operator", "Name service, AccountId operator_owner, AssetDefinitionId bond_asset, "
             "AccountId bond_vault, AssetDefinitionId fee_asset, AccountId fee_vault, quantity min_bond", "Admin"),
            ("kotoage", "bond", "Name service, quantity amount", "AssetOps"),
            ("kotoage", "request_unbond", "Name service, quantity amount", "AssetOps"),
            ("kotoage", "withdraw_bond", "Name service", "AssetOps"),
            ("kotoage", "set_unbond_delay", "int slots", "Admin"),
            ("kotoage", "heartbeat", "Name service, int slot, decimal health_bps", "Entry"),
            ("kotoage", "accrue_fees", "Name service, quantity amount", "AssetOps"),
            ("kotoage", "claim_fees", "Name service", "AssetOps"),
            ("view", "operator_state", "Name service", "anyone"),
            ("view", "unbond_state", "Name service", "anyone"),
        ])
        entries = []
        for _, name, _, role in rows:
            grant = {"Admin": "true,.admin", "AssetOps": "true,.assetOps",
                     "Entry": "true,.entry", "anyone": "false,.anyone"}[role]
            entries.append(f'⟨"operators.registry.{name}",{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_operator()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        unit, qty = bytes([6]), bytes([5, 2])
        for i, replacement in enumerate([
            _signature(1, 128, [6, 0], unit), _signature(252, 48, [7], unit),
            _signature(287, 64, [6], unit), _signature(374, 128, [6, 1], unit),
            _signature(733, 112, [6], unit), _signature(1018, 112, [6, 1, 0], unit),
            _signature(1305, 16, [], qty), _signature(1314, 80, [7, 7, 8, 0], unit),
            _signature(1378, 96, [6], qty), _signature(1675, 112, [6, 7, 8, 7, 7, 8, 2], unit),
            _signature(1933, 128, [6], unit), _signature(2310, 80, [1], unit),
            _signature(2369, 16, [], bytes([5, 6])), _signature(2377, 64, [], unit),
            _signature(2436, 80, [6], qty), _signature(2546, 160, [6], unit),
        ]):
            changed = list(calls)
            changed[i] = replacement
            lines.append(f"#guard !signatures {_operator(calls=changed)}")
        lines.append(f"#guard !signatures {_operator(calls=calls + [calls[8]])}")
        lines.append(f"#guard !signatures {_operator(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeOperatorImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
def inverted := grants.map fun e => {e with mutable := !e.mutable}
#guard actions.all fun a =>
  let other := if a = .request ∨ a.mask = 1 then AssetAccess.Role.anyone else .assetOps
  let wrong := grants.map fun e => {e with role := other}
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) && !decide (access inverted a) && !decide (access wrong a)
""", ROOT / "formal")

    def test_typed_fields_and_literals(self):
        fields = []
        kinds = {"AccountId": (7, ".account"), "int": (19, ".integer"), "decimal": (21, ".decimal"),
                 "AssetDefinitionId": (5, ".asset"), "quantity": (10, ".quantity")}
        for i, name in FIELDS.items():
            value, = re.findall(rf"state StateMap<Name, (\w+)> {name};", SOURCE)
            schema, kind = kinds[value]
            fields.append(f'⟨{i},"{name}",some 3,{schema},{kind}⟩')
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_operator(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "example : fields.length = 14 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild valid literal envelopes with mismatched schema, field or constant.
        for i in range(len(slots)):
            if i == 2:
                continue
            changed = list(slots)
            if i in (3, 5, 7, 10, 19, 21):
                changed[i] = _tag(7 if i != 7 else 8)
            elif i in FIELDS:
                changed[i] = slots[12 if i != 12 else 13]
            elif i in (1, 18, 22, 23, 24, 26, 28, 32, 35, 37):
                changed[i] = slots[18 if i != 18 else 1]
            elif i in (33, 36):
                other = _pointer(_frame(NAME, _fields(b"unbond_delay_slotS")), 3)
                changed[i] = _delay_key(other) if i == 33 else other
            else:
                changed[i] += 1
            lines.append(f"#guard !dataOK {_operator(changed)}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_literal_and_declaration(self):
        table = _errors()
        self.assertEqual(len(table), 542)
        wrong = table.replace(_variant(b"InvalidAssetPrecision", 20), _variant(b"InvalidAssetPrecision", 19))
        renamed = table.replace(b"OperatorMissing", b"operatorMissing")
        self.assertNotEqual(table, wrong)
        slots = [0] * 2 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_operator(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _operator([0] * 2 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 2 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
