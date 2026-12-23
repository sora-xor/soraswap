# SPDX-License-Identifier: Apache-2.0
"""ReferralRegistry image, callable metadata, constants and state layout."""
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
ARTIFACT = ROOT / "artifacts/baseline/referral/registry.to"
SOURCE = (ROOT / "contracts/referral/registry.ko").read_text()
PUBLIC = {"accrue": 1, "bind_member": 408, "bind_member_with_parent": 473, "claim": 578,
          "hajimari": 904, "main": 1126, "mirror_member": 1135, "registry_config": 1718}
SECTIONS = [(1, 215, "accrue"), (216, 157, "credit"), (373, 35, "bound"),
            (408, 65, "bind"), (473, 105, "parent"), (578, 326, "claim"),
            (904, 133, "init"), (1037, 89, "clear"), (1126, 9, "main"),
            (1135, 514, "mirror"), (1649, 69, "move"), (1718, 54, "config")]
FIELDS = {3: "RewardAsset", 6: "Treasury", 21: "ClaimThreshold", 11: "DirectShareBps",
          27: "ParentShareBps", 20: "MemberOwner", 10: "ParentMember", 17: "Accrued",
          19: "TotalAccrued", 22: "TotalClaimed", 23: "ClaimCount"}
SCALARS = (3, 6, 21, 11, 27)
MODEL = """
import SoraSwap.CodeReferralSpec
open SoraSwap CodeReferralBlocks CodeReferralABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeReferralBlocks.lean").read_text()
    code = [0] * 1772
    for pc, size, name in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and not any(code[pc:pc + size])
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum ReferralError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 14
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"ReferralRegistry::ReferralError")


def _table():
    slots = [0] * 35
    for i, code in [(4, 8), (7, 7), (9, 12), (12, 0), (18, 2)]:
        slots[i] = _tag(code)
    slots[2] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(0, 1), (8, 4), (14, 2), (15, 128), (28, -192), (29, 256), (30, 304),
                 (31, 176), (32, 13), (33, 192), (34, 5)]:
        slots[i] = n % (1 << 64)
    for i, n in [(5, 1), (13, 10000), (16, 28), (24, 1), (25, 0), (26, 10000)]:
        slots[i] = _number(n, decimal=i in (5, 13))
    slots[1] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in FIELDS.items():
        slots[i] = _path(name) if i in SCALARS else _pointer(_frame(NAME, _fields(name.encode())), 3)
    return slots


def _calls():
    unit, integer, qty, account = bytes([6]), bytes([5, 0]), bytes([5, 2]), bytes([5, 7])
    mirror = bytes([1, 13, 0, 0, 0]) + integer + qty + integer * 2 + qty * 3 + integer * 2 + qty * 3 + integer
    config = bytes([1, 5, 0, 0, 0, 5, 8]) + account + qty + integer * 2
    return [_signature(1, 128, [6, 2], unit), _signature(216, 64, [6, 2], unit),
            _signature(373, 48, [6], unit), _signature(408, 80, [6], unit),
            _signature(473, 96, [6, 6], unit), _signature(578, 128, [6], unit),
            _signature(904, 96, [8, 7, 2, 0, 0], unit), _signature(1037, 48, [6], unit),
            _signature(1126, 16, [], integer), _signature(1135, 192, [6], mirror, 14),
            _signature(1649, 80, [7, 7, 8, 2], unit), _signature(1718, 64, [], config, 6)]


def _referral(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(b"a", b"b", _errors() if declared is None else declared)
    body = _fields(_fields(b"ReferralRegistry"), b"k", ABI, bytes(8), b"x", b"y", bytes(8),
                   bytes(8), entries, _vector(*(_calls() if calls is None else calls)),
                   bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "referral.registry")


class ReferralImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained ReferralRegistry image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        roots = PUBLIC
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in roots.items()])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 1771)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"referral.registry",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def referral : CodeImage.File := {image}\n" + """
#guard decide (load referral = known)
#guard signatures referral && dataOK referral && decide (errorLiteral referral)
""", ROOT / "formal")

    def test_edges_and_payment_word(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)] + [1703]
        check_bundle(MODEL + f"def referral : CodeImage.File := {_referral(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load referral = known := by decide +kernel
example : (CodeImage.text referral).size = 1772 ∧
    (known.sections.flatMap Prod.snd).length = 1771 := by decide +kernel
example : CodeHeader.entries (CodeImage.header referral) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [1,0,0,1,0,0,0,0] ∧
    actions.map Action.width = [1,1,1,1,1,1,13,5] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_asset_if_needed",1703,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text referral) 1703 = 0x6000002c :=
  (fetched referral 1703 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,1772].all (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {referral with raw := referral.raw ^^^ (1 <<< (8*referral.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 0) = known)
#guard signatures referral && dataOK referral && decide (errorLiteral referral)
""", ROOT / "formal")

    def test_exhaustive_host_paths_and_ordered_payments(self):
        check_bundle(MODEL + f"def referral : CodeImage.File := {_referral(_table(), _words())}\n" + """
open CodeReferralMachine CodeReferralSpec
example : paths.length = 42 ∧ paths.Nodup := by decide +kernel
#guard paths.all fun p => interpret referral p == some (spec p)
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
def writes : Event → Bool
  | .write .. => true
  | _ => false
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _,log⟩ =>
    table == 2 && log.getLast? == some (.publish (.lit 2)) && !(log.any writes)
  | some ⟨.returned cells,log⟩ =>
    cells.length == p.action.width &&
      (log.any writes == (match p with
        | .accrue (.paid _ (.split false false)) => false
        | _ => decide (p.action ∈ [Action.init,.bind,.parent,.accrue,.claim])))
  | none => false
#guard paths.all fun p => match p with
  | .accrue (.paid ..) =>
    payments p == [.payment 1703 44 [.authority,fixed 6,fixed 3,.qty,.raw 0]]
  | .claim .paid =>
    payments p == [.payment 1703 44 [fixed 6,.authority,fixed 3,value 17,.raw 0]]
  | _ => (payments p).isEmpty
#guard (execute known (.claim .wrong)).map Result.final == some (.aborted 2 9)
#guard (execute known (.accrue .missing)).map Result.final == some (.aborted 2 12)
#guard (execute known (.accrue (.bad false))).map Result.final == some (.aborted 2 13)
#guard (execute known (.claim .self)).map Result.final == some (.aborted 2 14)
""", ROOT / "formal")

    def test_caller_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertCountEqual([(kind, name, " ".join(args.split()).rstrip(","), role)
                               for kind, name, args, role in rows], [
            ("kotoage", "bind_member", "Name member", "Entry"),
            ("kotoage", "bind_member_with_parent", "Name member, Name parent_member", "Entry"),
            ("kotoage", "accrue", "Name member, quantity amount", "AssetOps"),
            ("kotoage", "claim", "Name member", "AssetOps"),
            ("view", "mirror_member", "Name member", "anyone"),
            ("view", "registry_config", "", "anyone"),
            ("view", "main", "", "anyone"),
        ])
        self.assertIn("hajimari( AssetDefinitionId reward_asset, AccountId treasury, "
                      "quantity claim_threshold, int direct_share_bps, int parent_share_bps, )",
                      " ".join(SOURCE.split()))
        entries = ['⟨"referral.registry.hajimari",false,.initializer,.none⟩']
        for _, name, _, role in rows:
            grant = {"AssetOps": "true,.assetOps", "Entry": "true,.entry", "anyone": "false,.anyone"}[role]
            entries.append(f'⟨"referral.registry.{name}",{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_referral()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        unit, qty = bytes([6]), bytes([5, 2])
        for i, replacement in enumerate([
            _signature(1, 128, [6, 0], unit), _signature(216, 80, [6, 2], unit),
            _signature(373, 48, [6], qty), _signature(408, 80, [7], unit),
            _signature(473, 96, [6], unit), _signature(578, 96, [6], unit),
            _signature(904, 96, [8, 7, 2, 0, 2], unit), _signature(1038, 48, [6], unit),
            _signature(1126, 16, [], unit), _signature(1135, 192, [6], qty),
            _signature(1649, 80, [7, 7, 8, 0], unit), _signature(1718, 64, [], qty),
        ]):
            changed = list(calls)
            changed[i] = replacement
            lines.append(f"#guard !signatures {_referral(calls=changed)}")
        lines.append(f"#guard !signatures {_referral(calls=calls + [calls[8]])}")
        lines.append(f"#guard !signatures {_referral(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeReferralImage (access)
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
        kinds = {"AccountId": (7, ".account"), "int": (12, ".integer"), "Name": (9, ".name"),
                 "AssetDefinitionId": (4, ".asset"), "quantity": (18, ".quantity")}
        for i, name in FIELDS.items():
            if i in SCALARS:
                value, = re.findall(rf"state (\w+) {name};", SOURCE)
                key = "none"
            else:
                value, = re.findall(rf"state StateMap<Name, (\w+)> {name};", SOURCE)
                key = "some 9"
            schema, kind = kinds[value]
            fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_referral(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "example : fields.length = 11 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild valid literal envelopes with mismatched schema, field or constant.
        for i in range(len(slots)):
            if i == 2:
                continue
            changed = list(slots)
            if i in (4, 7, 9, 12, 18):
                changed[i] = _tag(7 if i != 7 else 8)
            elif i in FIELDS:
                changed[i] = slots[10 if i != 10 else 20]
            elif i in (1, 5, 13, 16, 24, 25, 26):
                changed[i] = slots[25 if i != 25 else 1]
            else:
                changed[i] += 1
            lines.append(f"#guard !dataOK {_referral(changed)}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_literal_and_declaration(self):
        table = _errors()
        self.assertEqual(len(table), 399)
        wrong = table.replace(_variant(b"InvalidRewardPrecision", 13), _variant(b"InvalidRewardPrecision", 12))
        renamed = table.replace(b"MemberMissing", b"memberMissing")
        self.assertNotEqual(table, wrong)
        slots = [0] * 2 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_referral(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _referral([0] * 2 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 2 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
