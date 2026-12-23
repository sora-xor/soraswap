# SPDX-License-Identifier: Apache-2.0
"""Bridge image, callable metadata, bound fields and exact host traces."""
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _path, _tag
from test_code_binding import _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_move_image import ERROR, QUANTITY, TRAP, _error, _variant
from test_code_plan_image import _number
from test_code_pool_inverse import _signature
from test_code_route_record import NAME, _image, _vector
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/baseline/bridge/sccp_bridge.to"
SOURCE = (ROOT / "contracts/bridge/sccp_bridge.ko").read_text()
PUBLIC = {"register_bridge_asset": 3560, "lock_to_remote": 2263, "finalize_inbound": 1676}
SECTIONS = [(88, 6, "abort"), (427, 55, "asset"), (686, 36, "proof"), (722, 43, "pause"),
            (765, 55, "route"), (1130, 57, "flag"), (1187, 65, "domain"), (1252, 57, "locked"),
            (1676, 339, "finalize"), (2263, 433, "lock"), (3209, 69, "move"),
            (3560, 239, "register"), (3937, 65, "key"), (4087, 71, "localAsset"),
            (4288, 71, "vault")]
FIELDS = {4: "RouteAssetKey", 17: "RouteEnabled", 18: "BridgeProofAuthority",
          22: "RegisteredAsset", 23: "AssetRegistrant", 27: "RouteOwner", 28: "AssetDecimals",
          32: "GuardianPausedAsset", 33: "AssetHomeDomain", 34: "AssetLockedTotal",
          37: "TreasuryAccount", 40: "ConsumedInbound", 44: "RegistryEnabled",
          45: "ListingFeeAsset", 46: "ListingFeeAmount", 47: "OutboundRoute",
          48: "NextOutboundNonce", 49: "OutboundSender", 50: "OutboundRecipient",
          51: "OutboundAmount", 52: "OutboundNonce", 53: "OutboundStatus",
          54: "AssetListingPaid", 57: "RouteLocalAsset", 59: "RouteVaultAccount"}
SCALARS = {18, 37, 44, 45, 46}
MODEL = """
import SoraSwap.CodeBridgeSpec
open SoraSwap CodeBridgeBlocks CodeBridgeABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeBridgeBlocks.lean").read_text()
    code = [0] * 4359
    for pc, size, name in SECTIONS:
        if name == "abort":
            words = TRAP
        else:
            body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
            words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and not any(code[pc:pc + size])
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum SccpBridgeError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 30
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"SccpBridge::SccpBridgeError")


def _table():
    slots = [0] * 60
    for i, code in [(3, 12), (14, 0), (19, 7), (31, 8), (35, 2)]:
        slots[i] = _tag(code)
    slots[5] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(0, -144), (1, 1), (2, 128), (8, 144), (10, 0), (20, 256),
                 (21, 160), (29, 4), (39, -176), (41, 288), (42, 176), (55, 136)]:
        slots[i] = n % (1 << 64)
    slots[6], slots[16], slots[56] = _number(0), _number(1), _number(28)
    slots[36] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in FIELDS.items():
        slots[i] = _path(name) if i in SCALARS else _pointer(_frame(NAME, _fields(name.encode())), 3)
    return slots


def _source_fields():
    kinds = {"AccountId": (19, ".account"), "int": (14, ".integer"), "Name": (3, ".name"),
             "AssetDefinitionId": (31, ".asset"), "quantity": (35, ".quantity")}
    fields = []
    for i, name in FIELDS.items():
        if i in SCALARS:
            value, = re.findall(rf"state (\w+) {name};", SOURCE)
            key = "none"
        else:
            (role, value), = re.findall(rf"state StateMap<(\w+), (\w+)> {name};", SOURCE)
            key = f"some {kinds[role][0]}"
        schema, kind = kinds[value]
        fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
    return "[" + ",".join(fields) + "]"


def _calls():
    unit, integer = bytes([6]), bytes([5, 0])
    return [_signature(427, 64, [6], unit), _signature(686, 48, [], unit),
            _signature(722, 64, [6], unit), _signature(765, 64, [6], unit),
            _signature(1130, 48, [8], integer), _signature(1187, 80, [6], integer),
            _signature(1252, 48, [6], bytes([5, 2])), _signature(1676, 176, [6, 6, 7, 2], unit),
            _signature(2263, 176, [6, 6, 6, 2], integer), _signature(3209, 80, [7, 7, 8, 2], unit),
            _signature(3560, 144, [6, 8, 0, 0], unit), _signature(3937, 80, [6], bytes([5, 6])),
            _signature(4087, 80, [6], bytes([5, 8])), _signature(4288, 80, [6], bytes([5, 7]))]


def _bridge(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    body = _fields(_fields(b"SccpBridge"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   entries, _vector(*(_calls() if calls is None else calls)), bytes(8),
                   _vector(b"a", b"b", _errors() if declared is None else declared), b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "bridge.sccp_bridge")


class BridgeImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained SccpBridge image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        for name, pc in PUBLIC.items():
            self.assertEqual([addr for method, addr in entries if method == name], [4 * pc])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 1661)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"bridge.sccp_bridge",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def bridge : CodeImage.File := {image}\n" + """
#guard decide (load bridge = known)
#guard signatures bridge && dataOK bridge && decide (errorLiteral bridge)
""", ROOT / "formal")

    def test_code_edges_catalog_and_mutations(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)]
        edits += [2013, 2694, 3263]
        check_bundle(MODEL + f"def bridge : CodeImage.File := {_bridge(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load bridge = known := by decide +kernel
example : (CodeImage.text bridge).size = 4359 ∧
    (known.sections.flatMap Prod.snd).length = 1661 := by decide +kernel
example : CodeHeader.entries (CodeImage.header bridge) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [1,5,3] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_asset_if_needed",3263,44),("settle_inbound",2013,34),
     ("spend_outbound",2694,35)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text bridge) 2013 = 0x60000022 :=
  (fetched bridge 2013 0x60000022 (by rw [whole]; decide +kernel)).2
example : CodeFlow.fetch (CodeImage.text bridge) 2694 = 0x60000023 :=
  (fetched bridge 2694 0x60000023 (by rw [whole]; decide +kernel)).2
example : [0,87,94,426,482,685,820,1129,1309,1675,2015,2262,2696,3208,3278,
    3559,3799,3936,4002,4086,4158,4287,4359].all
    (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {bridge with raw := bridge.raw ^^^ (1 <<< (8*bridge.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 426) = known)
""", ROOT / "formal")

    def test_all_paths_and_reversed_transfers(self):
        check_bundle(MODEL + f"def bridge : CodeImage.File := {_bridge(_table(), _words())}\n" + """
open CodeBridgeMachine CodeBridgeSpec
example : paths.length = 91 ∧ paths.Nodup := by decide +kernel
#guard paths.all fun p => interpret bridge p == some (spec p)
def effects : Event → Bool
  | .payment .. | .write .. => true
  | _ => false
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _, log⟩ =>
    table == 5 && log.getLast? == some (.publish (.lit 5)) && !(log.any effects)
  | some ⟨.returned _, log⟩ => log.any effects
  | none => false
#guard payments (.register .paid) ==
  [.payment 3263 44 [.authority,.field 37,.field 45,.field 46,.raw 0]]
#guard payments (.register .treasury) == [] && payments (.register .free) == []
#guard payments (.lock false (.moved false false false)) ==
  [.payment 3263 44 [.authority,.field 59,.field 57,.qty,.raw 0]]
#guard payments (.finalize true (.released false true)) ==
  [.payment 3263 44 [.field 59,.recipient,.field 57,.qty,.raw 0]]
#guard payments (.finalize true (.vault true true)) == []
#guard payments (.lock true (.burned true)) == [.payment 2694 35 [.authority,.field 57,.qty]]
#guard payments (.finalize true (.minted true)) == [.payment 2013 34 [.recipient,.field 57,.qty]]
#guard (execute known (.lock false (.burned false))).map Result.final == some (.returned (.lit 16))
#guard (execute known (.lock false (.burned true))).map Result.final == some (.returned (.field 48))
#guard (execute known (.finalize false (.short false false false))).map Result.final == some (.aborted 5 30)
#guard (execute known .unauthorized).map Result.final == some (.aborted 5 3)
""", ROOT / "formal")

    def test_caller_roles_and_cs1_shapes(self):
        methods = [(fn, args, role) for fn, args, role in re.findall(
            r"kotoage fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
            if role == "AssetOps" or fn in PUBLIC]
        self.assertEqual([(fn, role, " ".join(args.split()).rstrip(",")) for fn, args, role in methods], [
            ("register_bridge_asset", "AssetOps", "Name asset_key, AssetDefinitionId asset, "
             "int home_domain, int decimals"),
            ("lock_to_remote", "AssetOps", "Name route, Name transfer, Name recipient, quantity amount"),
            ("finalize_inbound", "AssetOps", "Name route, Name message_id, AccountId recipient, quantity amount"),
        ])
        entries = ",".join(f'⟨"bridge.sccp_bridge.{fn}",true,.assetOps,.none⟩' for fn, _, _ in methods)
        lines = [MODEL, f"def good : CodeImage.File := {_bridge()}",
                 f"def grants : List AssetAccess.Entry := [{entries}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        unit, integer = bytes([6]), bytes([5, 0])
        # Keep the public directory intact while changing each callable row in isolation.
        for i, bad in enumerate([
            _signature(427, 64, [7], unit), _signature(686, 48, [6], unit),
            _signature(722, 48, [6], unit), _signature(766, 64, [6], unit),
            _signature(1130, 48, [8], unit), _signature(1187, 80, [8], integer),
            _signature(1252, 48, [6], integer), _signature(1676, 176, [6, 6, 6, 2], unit),
            _signature(2263, 176, [6, 6, 7, 2], integer), _signature(3209, 80, [7, 7, 8, 1], unit),
            _signature(3560, 144, [6, 8, 0], unit), _signature(3937, 80, [6], bytes([5, 7])),
            _signature(4087, 80, [6], bytes([5, 6])), _signature(4288, 80, [6], bytes([5, 8])),
        ]):
            changed = list(calls)
            changed[i] = bad
            lines.append(f"#guard !signatures {_bridge(calls=changed)}")
        lines.append(f"#guard !signatures {_bridge(calls=calls + [calls[7]])}")
        lines.append(f"#guard !signatures {_bridge(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeBridgeImage (access)
example : actions.all (fun m => decide (access grants m)) = true ∧
    ¬ access (grants ++ grants) .lock ∧
    ¬ access [⟨"bridge.sccp_bridge.register_bridge_asset",true,.admin,.none⟩] .register ∧
    ¬ access [⟨"bridge.sccp_bridge.lock_to_remote",false,.assetOps,.none⟩] .lock ∧
    ¬ access [⟨"bridge.sccp_bridge.finalize_inbound",true,.admin,.none⟩] .finalize := by decide +kernel
""", ROOT / "formal")

    def test_typed_storage_and_scalar_bindings(self):
        self.assertIn("require(decimals >= 0 && decimals <= 28, SccpBridgeError::InvalidDecimals);", SOURCE)
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_bridge(slots)}",
                 f"example : fields = {_source_fields()} := by decide +kernel",
                 "example : fields.length = 25 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild valid literal envelopes with mismatched schemas, scalar paths or map names.
        for i, replacement, field in [(3, _tag(8), 4), (14, _tag(2), 17), (19, _tag(12), 18),
                                      (31, _tag(12), 32), (35, _tag(0), 34),
                                      (18, slots[37], 18), (37, slots[18], 37), (44, slots[17], 44),
                                      (45, slots[22], 45), (46, slots[54], 46), (4, slots[47], 4),
                                      (40, slots[53], 40), (48, slots[52], 48), (49, slots[59], 49),
                                      (50, slots[47], 50), (51, slots[34], 51), (57, slots[22], 57)]:
            changed = list(slots)
            changed[i] = replacement
            pos = list(FIELDS).index(field)
            lines.append(f"#guard !decide (typed {_bridge(changed)} fields[{pos}])")
        for i, replacement in [(0, slots[39]), (1, slots[10]), (2, slots[55]), (8, slots[42]),
                               (10, slots[1]), (20, slots[41]), (21, slots[8]), (29, slots[1]),
                               (39, slots[0]), (41, slots[20]), (42, slots[21]), (55, slots[2]),
                               (6, slots[36]), (16, slots[6]), (36, slots[6]), (56, _number(27))]:
            changed = list(slots)
            changed[i] = replacement
            lines.append(f"def bad{i} : CodeImage.File := {_bridge(changed)}")
            if i in (6, 16, 36, 56):
                lines.append(f"#guard !numbers.all fun p => decide (CodeQuoteLiterals.numeric bad{i} p.1 p.2)")
            else:
                lines.append(f"#guard !constants.all fun p => CodeBinding.scalar bad{i} p.1 == some p.2")
        lines.append("#guard !dataOK bad56 && !dataOK bad39")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_slot_and_declaration_match_source(self):
        table = _errors()
        self.assertEqual(len(table), 798)
        wrong = table.replace(_variant(b"ReleaseExceedsLocked", 30), _variant(b"ReleaseExceedsLocked", 29))
        swapped = table.replace(b"AssetPaused", b"assetPaused")
        self.assertNotEqual(table, wrong)
        slots = [0] * 5 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_bridge(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (swapped, swapped)]):
            bad = _bridge([0] * 5 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 5 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
