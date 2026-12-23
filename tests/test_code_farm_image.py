# SPDX-License-Identifier: Apache-2.0
"""Check the farm image, entrypoints, transfer operands, storage and error bindings."""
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
ARTIFACT = ROOT / "artifacts/baseline/farms/farm.to"
SOURCE = (ROOT / "contracts/farms/farm.ko").read_text()
PUBLIC = {"claim": 759, "farm_config": 1070, "farm_state": 1115, "fund_rewards": 1169,
          "hajimari": 1256, "main": 1392, "mirror_position": 1401, "position_reward_debt": 1671,
          "stake": 1790, "sync_slot": 2093, "unstake": 2472}
SECTIONS = [(1, 518, "accrue"), (519, 100, "owner"), (619, 81, "carry"),
            (700, 59, "checked"), (759, 311, "claim"), (1070, 45, "config"),
            (1115, 54, "state"), (1169, 87, "fund"), (1256, 136, "initFarm"),
            (1392, 9, "main"), (1401, 201, "mirror"), (1602, 69, "move"),
            (1671, 119, "debt"), (1790, 303, "stake"), (2093, 24, "sync"),
            (2117, 355, "advance"), (2472, 213, "unstake")]
GLOBALS = {34: "StakeAsset", 26: "RewardAsset", 29: "Treasury", 35: "RewardRate",
           15: "TotalStaked", 38: "RewardBudget", 31: "RewardDistributed", 36: "CurrentSlot",
           37: "LastAccrualSlot", 3: "GlobalRewardIndex", 16: "RewardIndexRemainder",
           17: "RewardIndexBasis"}
MAPS = {20: "PositionOwner", 1: "StakeOf", 14: "Accrued", 5: "RewardDebt",
        6: "CarryDebt", 32: "PositionClaimed"}
TAGS = {0: 12, 2: 2, 4: 0, 7: 1, 22: 7, 27: 8}
MODEL = """
import SoraSwap.CodeFarmQuestions
open SoraSwap CodeFarmBlocks CodeFarmABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeFarmBlocks.lean").read_text()
    code = [0]
    for pc, size, name in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and pc == len(code)
        code.extend(words)
    return code


def _errors():
    enum, = re.findall(r"error enum FarmError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 10
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows), identity=b"Farm::FarmError")


def _table():
    slots = [None] * 41
    for i, code in TAGS.items():
        slots[i] = _tag(code)
    for i, name in GLOBALS.items():
        slots[i] = _pointer(_frame(PATH, _fields(name.encode())))
    for i, name in MAPS.items():
        slots[i] = _pointer(_frame(NAME, _fields(name.encode())), 3)
    for i, n in [(9, 1), (18, 128), (23, -144), (24, 2), (25, 256), (30, 4), (33, 144), (40, 8)]:
        slots[i] = n % (1 << 64)
    for i, n in [(10, 0), (11, 10**9), (12, 10**9), (13, 28), (19, 0), (28, 1), (39, 1)]:
        slots[i] = _number(n, decimal=i in (10, 12, 28))
    slots[8] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    slots[21] = _pointer(_frame(ERROR, _errors()))
    assert None not in slots
    return slots


def _calls(wrong=None):
    unit, integer, decimal, qty = bytes([6]), bytes([5, 0]), bytes([5, 1]), bytes([5, 2])
    account, asset = bytes([5, 7]), bytes([5, 8])
    config = bytes([1, 4, 0, 0, 0]) + asset * 2 + account + qty
    state = bytes([1, 4, 0, 0, 0]) + integer * 3 + decimal
    mirror = bytes([1, 8, 0, 0, 0]) + integer + qty * 7
    debt = bytes([1, 2, 0, 0, 0]) + integer + decimal
    rows = [(1, 128, [6], unit, 1), (519, 64, [6, 7], unit, 1),
            (619, 48, [2], decimal, 1), (700, 48, [1], qty, 1), (759, 144, [6], unit, 1),
            (1070, 64, [], config, 5), (1115, 80, [], state, 5), (1169, 112, [2], qty, 1),
            (1256, 64, [8, 8, 7, 2], unit, 1), (1392, 16, [], integer, 1),
            (1401, 112, [6], mirror, 9), (1602, 80, [7, 7, 8, 2], unit, 1),
            (1671, 64, [6], debt, 3), (1790, 128, [6, 2], unit, 1),
            (2093, 48, [], qty, 1), (2117, 112, [0], qty, 1), (2472, 128, [6, 2], unit, 1)]
    return [_signature(pc, frame, args, (unit if result != unit else qty) if i == wrong else result, width)
            for i, (pc, frame, args, result, width) in enumerate(rows)]


def _farm(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(_errors() if declared is None else declared, b"b", b"c")
    body = _fields(_fields(b"Farm"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   entries, _vector(*(_calls() if calls is None else calls)), bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "farms.farm")


class FarmImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmQuestions")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained Farm image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in PUBLIC.items()])
        code = _words()
        self.assertEqual(len(code), 2685)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                self.assertEqual(unpack_from(f"<{size}I", raw, offset + pc * 4), tuple(code[pc:pc + size]))
        image = f'⟨"farms.farm",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def farm : CodeImage.File := {image}\n" + """
open CodeFarmMachine CodeFarmQuestions CodeFarmSpec
#guard decide (load farm = known)
#guard signatures farm && dataOK farm && decide (errorLiteral farm)
#guard paths.all fun p => interpret farm p == some (spec p)
""", ROOT / "formal")

    def test_sections_and_transfer_word(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)]
        edits.extend([908, 1223, 1656, 1873, 2583])
        check_bundle(MODEL + f"def farm : CodeImage.File := {_farm(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load farm = known := by decide +kernel
example : (CodeImage.text farm).size = 2685 ∧
    (known.sections.flatMap Prod.snd).length = 2684 := by decide +kernel
example : CodeHeader.entries (CodeImage.header farm) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [1,0,0,1,0,0,0,0,1,0,1] ∧
    actions.map Action.width = [1,4,4,1,1,1,8,2,1,1,1] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_asset_if_needed",1656,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text farm) 1656 = 0x6000002c :=
  (fetched farm 1656 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,2685].all (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {farm with raw := farm.raw ^^^ (1 <<< (8*farm.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 0) = known)
#guard signatures farm && dataOK farm && decide (errorLiteral farm)
""", ROOT / "formal")

    def test_ordered_payment_calls_and_failures(self):
        check_bundle(MODEL + f"def farm : CodeImage.File := {_farm(_table(), _words())}\n" + """
open CodeFarmMachine CodeFarmQuestions CodeFarmSpec
example : paths.length = 65 ∧ paths.Nodup := by decide +kernel
def moves : Event → Bool
  | .payment .. | .call _ .move _ => true
  | _ => false
def expected : Path → List Event
  | .fund true => [.call 1223 .move [.authority,treasury,global 26,.qty]]
  | .stake (some _) => [.call 1873 .move [.authority,treasury,global 34,.qty]]
  | .unstake (some true) => [.call 2583 .move [treasury,.authority,global 34,.qty]]
  | .claim (some (custom,true)) => [.call 908 .move [treasury,.authority,global 26,payout custom]]
  | .move (some false) => [.payment 1656 44 [.src,.dst,.asset,.qty,.raw 0]]
  | _ => []
#guard paths.all fun p => interpret farm p == some (spec p)
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _,log⟩ =>
    table == 21 && log.getLast? == some (.publish (.lit 21)) && !(log.any moves)
  | some ⟨.returned cells,log⟩ =>
    cells.length == p.frame.width && log.filter moves == expected p
  | none => false
def failures : List Path := [.owner none,.owner (some false),.advance .rewind,.fund false,
  .stake none,.unstake (some false),.claim (some (false,false)),.checked false,
  .claim none,.move (some true)]
#guard failures.zipIdx.all fun (p,i) => (execute known p).map Result.final == some (.aborted 21 (i+1))
def bad (pc : Nat) := {farm with raw := farm.raw ^^^ (1 <<< (8*farm.offset+32*pc))}
def calls : List (Path × Nat) := [(.claim (some (true,true)),908),(.fund true,1223),(.move (some false),1656),
  (.stake (some true),1873),(.unstake (some true),2583)]
#guard calls.all fun (p,pc) => interpret (bad pc) p != some (spec p)
""", ROOT / "formal")

    def test_caller_roles_and_callable_abi(self):
        args, = re.findall(r"hajimari\(([^)]*)\)", SOURCE)
        self.assertEqual(" ".join(args.split()).rstrip(","),
                         "AssetDefinitionId stake_asset, AssetDefinitionId reward_asset, "
                         "AccountId treasury, quantity reward_rate")
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertCountEqual([(kind, name, " ".join(args.split()).rstrip(","), role)
                               for kind, name, args, role in rows], [
            ("view", "main", "", "anyone"),
            ("kotoage", "sync_slot", "", "Entry"),
            ("kotoage", "fund_rewards", "quantity amount", "AssetOps"),
            ("kotoage", "stake", "Name position, quantity amount", "AssetOps"),
            ("kotoage", "unstake", "Name position, quantity amount", "AssetOps"),
            ("kotoage", "claim", "Name position", "AssetOps"),
            ("view", "farm_config", "", "anyone"),
            ("view", "farm_state", "", "anyone"),
            ("view", "position_reward_debt", "Name position", "anyone"),
            ("view", "mirror_position", "Name position", "anyone"),
        ])
        entries = ['⟨"farms.farm.hajimari",false,.initializer,.none⟩']
        for _, name, _, role in rows:
            grant = {"AssetOps": "true,.assetOps", "Entry": "true,.entry",
                     "anyone": "false,.anyone"}[role]
            entries.append(f'⟨"farms.farm.{name}",{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_farm()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        for i in range(len(calls)):
            lines.append(f"#guard !signatures {_farm(calls=_calls(wrong=i))}")
        lines.append(f"#guard !signatures {_farm(calls=calls + [calls[11]])}")
        lines.append(f"#guard !signatures {_farm(calls=calls[:-1])}")
        # Swap the helper destination and asset operand types.
        calls[11] = _signature(1602, 80, [7, 8, 7, 2], bytes([6]))
        lines.append(f"#guard !signatures {_farm(calls=calls)}")
        check_bundle("\n".join(lines) + """
open CodeFarmImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
def inverted := grants.map fun e => {e with mutable := !e.mutable}
#guard actions.all fun a =>
  let other := if a.mask = 1 then AssetAccess.Role.anyone else .assetOps
  let wrong := grants.map fun e => {e with role := other}
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) && !decide (access inverted a) && !decide (access wrong a)
""", ROOT / "formal")

    def test_typed_fields_and_literals(self):
        fields = []
        kinds = {"AccountId": (22, ".account"), "int": (4, ".integer"), "decimal": (7, ".decimal"),
                 "AssetDefinitionId": (27, ".asset"), "quantity": (2, ".quantity")}
        indices = {name: i for i, name in (GLOBALS | MAPS).items()}
        rows = re.findall(r"state (?:StateMap<Name, )?(\w+)>? (\w+);", SOURCE)
        self.assertCountEqual([name for _, name in rows], indices)
        for value, name in rows:
            i = indices[name]
            if i in MAPS:
                self.assertIn(f"state StateMap<Name, {value}> {name};", SOURCE)
            else:
                self.assertIn(f"state {value} {name};", SOURCE)
            schema, kind = kinds[value]
            key = "some 0" if i in MAPS else "none"
            fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_farm(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "example : fields.length = 18 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        for i, original in enumerate(slots):
            if i == 21:
                continue
            changed = list(slots)
            if i in TAGS:
                changed[i] = _tag(7 if i != 22 else 8)
            elif i in GLOBALS:
                changed[i] = slots[34 if i != 34 else 26]
            elif i in MAPS:
                changed[i] = slots[1 if i != 1 else 14]
            elif isinstance(original, int):
                changed[i] += 1
            else:
                changed[i] = slots[8 if i != 8 else 10]
            lines.append(f"#guard !dataOK {_farm(changed)}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_literal_and_declaration(self):
        table = _errors()
        self.assertEqual(len(table), 263)
        wrong = table.replace(_variant(b"SelfTransfer", 10), _variant(b"SelfTransfer", 9))
        renamed = table.replace(b"StakerMismatch", b"stakerMismatch")
        self.assertNotEqual(table, wrong)
        slots = [0] * 21 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_farm(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _farm([0] * 21 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 21 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
