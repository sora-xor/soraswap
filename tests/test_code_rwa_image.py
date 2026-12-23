# SPDX-License-Identifier: Apache-2.0
"""RwaMarket code slices, callable metadata, state schema and guard traces."""
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _tag
from test_code_binding import _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_move_image import ERROR, QUANTITY, TRAP, _error, _variant
from test_code_plan_image import _number
from test_code_pool_inverse import _signature
from test_code_route_record import NAME, _image, _vector
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/baseline/rwa/market.to"
# The retained source of this retired image. See formal/baseline/README.md.
SOURCE = (ROOT / "formal/baseline/market.ko").read_text()
PUBLIC = {"issue_lot": 479, "report_nav": 1087, "set_settlement_window": 2150,
          "request_redemption": 1219, "settle_redemption": 2215, "cancel_redemption": 129}
SECTIONS = [(1, 87, "controller"), (88, 6, "abort"), (94, 35, "existsCode"), (129, 340, "cancel"),
            (479, 193, "issue"), (681, 96, "market"), (1087, 132, "report"),
            (1219, 704, "request"), (1923, 62, "reserved"), (2150, 65, "window"),
            (2215, 631, "settle"), (2846, 57, "period")]
MAPS = {2: "MarketController", 10: "RedemptionStatus", 13: "RedemptionOwner",
        14: "RedemptionShareAsset", 16: "RedemptionShares", 18: "MarketReservedShares",
        24: "MarketShareAsset", 25: "MarketNavAsset", 26: "MarketNavPerShare",
        28: "MarketTotalShares", 29: "MarketStatus", 30: "RedemptionMarket",
        31: "RedemptionPayout", 33: "RedemptionNavPerShare", 34: "RedemptionDeadlineSlot",
        46: "MarketSettlementWindowSlots"}
MODEL = """
import SoraSwap.CodeRwaSpec
open SoraSwap CodeRwaBlocks CodeRwaABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeRwaBlocks.lean").read_text()
    code = [0] * 2903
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
    enum, = re.findall(r"error enum RwaError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 16
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"RwaMarket::RwaError")


def _table():
    slots = [0] * 55
    for i, code in [(1, 12), (3, 7), (11, 0), (15, 8), (17, 2), (27, 1)]:
        slots[i] = _tag(code)
    slots[4] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(0, 1), (5, -144), (6, 256), (7, 128), (8, 136), (9, 264), (20, 144),
                 (36, -176), (37, 288), (38, 160), (39, 168), (40, 280), (41, 152), (42, 296),
                 (44, 176), (48, -192), (49, 304), (50, 184), (51, 312), (53, 192)]:
        slots[i] = n % (1 << 64)
    for i, n in [(12, 1), (19, 3), (21, 0), (45, 28), (47, 1000000), (52, 2), (54, 7200)]:
        slots[i] = _number(n)
    slots[22], slots[43] = _number(0, True), _number(1, True)
    slots[23] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in MAPS.items():
        slots[i] = _pointer(_frame(NAME, _fields(name.encode())), 3)
    return slots


def _source_fields():
    kinds = {"AccountId": (3, ".account"), "int": (11, ".integer"), "Name": (1, ".name"),
             "AssetDefinitionId": (15, ".asset"), "quantity": (17, ".quantity"),
             "decimal": (27, ".decimal")}
    fields = []
    for i, name in MAPS.items():
        (role, value), = re.findall(rf"state StateMap<(\w+), (\w+)> {name};", SOURCE)
        schema, kind = kinds[value]
        fields.append(f'⟨{i},"{name}",some {kinds[role][0]},{schema},{kind}⟩')
    return "[" + ",".join(fields) + "]"


def _calls():
    unit, name, qty, integer = bytes([6]), bytes([5, 6]), bytes([5, 2]), bytes([5, 0])
    return [_signature(1, 96, [6], unit), _signature(94, 48, [6], unit),
            _signature(129, 144, [6], unit), _signature(479, 96, [6, 8, 8, 1, 2], unit),
            _signature(681, 64, [6], name), _signature(1087, 112, [6, 1, 2, 0], unit),
            _signature(1219, 176, [6, 6, 2], unit), _signature(1923, 64, [6], qty),
            _signature(2150, 96, [6, 0], unit), _signature(2215, 192, [6], qty),
            _signature(2846, 48, [6], integer)]


def _rwa(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    body = _fields(_fields(b"RwaMarket"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   entries, _vector(*(_calls() if calls is None else calls)), bytes(8),
                   _vector(b"a", b"b", _errors() if declared is None else declared), b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "rwa.market")


class RwaImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained RwaMarket image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        for name, pc in PUBLIC.items():
            self.assertEqual([addr for method, addr in entries if method == name], [4 * pc])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 2408)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"rwa.market",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def manager : CodeImage.File := {image}\n" + """
#guard decide (load manager = known)
#guard signatures manager && dataOK manager && decide (errorLiteral manager)
""", ROOT / "formal")

    def test_code_edges_catalog_and_mutations(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)]
        edits += [370, 1586, 2633, 2661]
        check_bundle(MODEL + f"def manager : CodeImage.File := {_rwa(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load manager = known := by decide +kernel
example : (CodeImage.text manager).size = 2903 ∧
    (known.sections.flatMap Prod.snd).length = 2408 := by decide +kernel
example : CodeHeader.entries (CodeImage.header manager) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [0,0,0,1,1,1] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("cancel_redemption",370,44),("request_redemption",1586,44),
     ("settle_redemption",2633,44),("settle_redemption",2661,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text manager) 2661 = 0x6000002c :=
  (fetched manager 2661 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,469,478,672,680,777,1086,1985,2149,2903].all
    (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {manager with raw := manager.raw ^^^ (1 <<< (8*manager.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 777) = known)
""", ROOT / "formal")

    def test_all_paths_and_settlement_order(self):
        check_bundle(MODEL + f"def manager : CodeImage.File := {_rwa(_table(), _words())}\n" + """
open CodeRwaMachine CodeRwaSpec
example : paths.length = 56 ∧ paths.Nodup := by decide +kernel
#guard paths.all fun p => interpret manager p == some (spec p)
def effects : Event → Bool
  | .payment .. | .write .. => true
  | _ => false
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _, log⟩ =>
    table == 4 && log.getLast? == some (.publish (.lit 4)) && !(log.any effects)
  | some ⟨.returned _, log⟩ => log.any effects
  | none => false
#guard payments (.settle .ok) == [
  .payment 2633 44 [.authority,.field 13,.field 25,.field 31,.raw 0],
  .payment 2661 44 [.subject,.authority,.field 14,.field 16,.raw 0]]
#guard payments (.cancel .ok) == [.payment 370 44 [.subject,.field 13,.field 14,.field 16,.raw 0]]
#guard payments (.request (.ok true false)) ==
  [.payment 1586 44 [.authority,.subject,.field 24,.qty,.raw 0]]
#guard (execute known (.settle .ok)).map Result.final == some (.returned (.field 31))
#guard (execute known (.settle .expired)).map Result.final == some (.aborted 4 15)
#guard (execute known (.request (.dust true))).map Result.final == some (.aborted 4 14)
""", ROOT / "formal")


    def test_caller_roles_and_cs1_shapes(self):
        methods = re.findall(r"kotoage fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertEqual([(fn, role, " ".join(args.split()).rstrip(",")) for fn, args, role in methods], [
            ("issue_lot", "Admin", "Name market_id, AssetDefinitionId share_asset, "
             "AssetDefinitionId nav_asset, decimal initial_nav_per_share, quantity total_shares"),
            ("report_nav", "Admin", "Name market_id, decimal nav_per_share, quantity total_shares, int status"),
            ("set_settlement_window", "Admin", "Name market_id, int window_slots"),
            ("request_redemption", "AssetOps", "Name market_id, Name redemption_id, quantity shares"),
            ("settle_redemption", "AssetOps", "Name redemption_id"),
            ("cancel_redemption", "AssetOps", "Name redemption_id"),
        ])
        entries = ",".join(f'⟨"rwa.market.{fn}",true,.{role[:1].lower() + role[1:]},.none⟩'
                           for fn, _, role in methods)
        lines = [MODEL, f"def good : CodeImage.File := {_rwa()}",
                 f"def grants : List AssetAccess.Entry := [{entries}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        # Duplicate, omit or mistype a callable without changing the entry table.
        for i, bad in enumerate([
            _signature(1, 96, [0], bytes([6])), _signature(94, 64, [6], bytes([6])),
            _signature(129, 128, [6], bytes([6])), _signature(479, 96, [6, 8, 8, 2, 1], bytes([6])),
            _signature(681, 64, [6], bytes([5, 8])), _signature(1087, 112, [6, 1, 0, 2], bytes([6])),
            _signature(1219, 176, [6, 2], bytes([6])), _signature(1923, 64, [6], bytes([5, 1])),
            _signature(2150, 96, [6, 2], bytes([6])), _signature(2215, 192, [6], bytes([6])),
            _signature(2846, 48, [6], bytes([5, 1])),
        ]):
            changed = list(calls)
            changed[i] = bad
            lines.append(f"#guard !signatures {_rwa(calls=changed)}")
        lines.append(f"#guard !signatures {_rwa(calls=calls + [calls[3]])}")
        lines.append(f"#guard !signatures {_rwa(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeRwaImage (access)
example : actions.all (fun m => decide (access grants m)) = true ∧
    ¬ access (grants ++ grants) .issue ∧
    ¬ access [⟨"rwa.market.issue_lot",true,.assetOps,.none⟩] .issue ∧
    ¬ access [⟨"rwa.market.settle_redemption",true,.admin,.none⟩] .settle ∧
    ¬ access [⟨"rwa.market.cancel_redemption",false,.assetOps,.none⟩] .cancel := by decide +kernel
""", ROOT / "formal")

    def test_typed_storage_and_scalar_bindings(self):
        self.assertIn("const int DEFAULT_SETTLEMENT_WINDOW_SLOTS = 7200;", SOURCE)
        self.assertIn("const int MAX_SETTLEMENT_WINDOW_SLOTS = 1000000;", SOURCE)
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_rwa(slots)}",
                 f"example : fields = {_source_fields()} := by decide +kernel",
                 "example : fields.length = 16 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild each replacement envelope to distinguish semantics from hash validation.
        for i, replacement, pos in [(1, _tag(0), 0), (3, _tag(8), 2), (11, _tag(12), 1),
                                    (15, _tag(7), 3), (17, _tag(1), 4), (27, _tag(2), 8),
                                    (2, slots[13], 0), (10, slots[29], 1), (14, slots[24], 3),
                                    (18, slots[28], 5), (25, slots[24], 7), (26, slots[33], 8),
                                    (30, slots[13], 11), (31, slots[16], 12), (34, slots[46], 14)]:
            changed = list(slots)
            changed[i] = replacement
            lines.append(f"#guard !decide (typed {_rwa(changed)} fields[{pos}])")
        for i, replacement in [(12, slots[52]), (19, slots[12]), (21, slots[22]), (22, slots[23]),
                               (23, slots[21]), (43, slots[12]), (45, _number(27)),
                               (47, _number(1000001)), (52, slots[19]), (54, _number(7201)),
                               (5, slots[36]), (36, slots[48]), (48, slots[5]), (51, slots[49])]:
            changed = list(slots)
            changed[i] = replacement
            lines.append(f"def bad{i} : CodeImage.File := {_rwa(changed)}")
            if i in (5, 36, 48, 51):
                lines.append(f"#guard !constants.all fun p => CodeBinding.scalar bad{i} p.1 == some p.2")
            else:
                lines.append(f"#guard !numbers.all fun p => decide (CodeQuoteLiterals.numeric bad{i} p.1 p.2)")
        lines.append("#guard !dataOK bad54 && !dataOK bad48")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_slot_and_declaration_match_source(self):
        table = _errors()
        self.assertEqual(len(table), 477)
        wrong = table.replace(_variant(b"SettlementDeadlinePassed", 15),
                              _variant(b"SettlementDeadlinePassed", 14))
        swapped = table.replace(b"ControllerMismatch", b"controllerMismatch")
        self.assertNotEqual(table, wrong)
        slots = [0, 0, 0, 0, _pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_rwa(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (swapped, swapped)]):
            bad = _rwa([0, 0, 0, 0, _pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 4 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
