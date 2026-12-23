# SPDX-License-Identifier: Apache-2.0
"""PortfolioMargin image, callable metadata, constants and state layout."""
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
ARTIFACT = ROOT / "artifacts/baseline/margin/portfolio_margin.to"
SOURCE = (ROOT / "contracts/margin/portfolio_margin.ko").read_text()
PUBLIC = {"account_health": 1, "approve_exposure": 275, "deposit_collateral": 645,
          "exposure_approval": 976, "liquidate_account": 1033, "liquidation_penalty_bps": 1701,
          "lock_exposure": 1720, "main": 1898, "market_state": 1974, "register_market": 2503,
          "release_exposure": 2676, "set_liquidation_penalty": 2813, "withdraw_collateral": 2878}
SECTIONS = [(1, 209, "health"), (210, 65, "marketOf"), (275, 112, "approve"),
            (387, 55, "accountExists"), (442, 40, "checkMarket"), (482, 87, "accountOwner"),
            (569, 35, "marketExists"), (604, 41, "controller"), (645, 331, "deposit"),
            (976, 57, "approval"), (1033, 611, "liquidate"), (1644, 57, "penaltyOf"),
            (1701, 19, "penalty"), (1720, 178, "lock"), (1898, 9, "main"),
            (1907, 67, "ownerOf"), (1974, 121, "market"), (2095, 131, "move"),
            (2226, 277, "recalc"), (2503, 173, "register"), (2676, 137, "release"),
            (2813, 65, "configure"), (2878, 288, "withdraw")]
FIELDS = {20: "MarketOwner", 33: "MarketCollateralAsset", 23: "MarketCollateralVault",
          39: "MarketRiskWeightBps", 32: "MarketLiquidationThresholdBps", 37: "MarketLiquidationPenaltyBps",
          1: "AccountOwner", 15: "AccountMarket", 3: "AccountCollateral", 5: "AccountExposure",
          18: "AccountExposureApproval", 6: "AccountHealthBps", 8: "LiquidationCount"}
MODEL = """
import SoraSwap.CodeMarginSpec
open SoraSwap CodeMarginBlocks CodeMarginABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    src = (ROOT / "formal/SoraSwap/CodeMarginBlocks.lean").read_text()
    code = [0] * 3166
    for pc, size, name in SECTIONS:
        body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
        words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size and not any(code[pc:pc + size])
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum MarginError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 19
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"PortfolioMargin::MarginError")


def _table():
    slots = [0] * 47
    for i, code in [(0, 12), (4, 2), (7, 1), (9, 0), (19, 7), (34, 8)]:
        slots[i] = _tag(code)
    slots[17] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(10, 5), (14, 1), (16, 2), (21, -144), (22, 128), (24, 4), (25, 144),
                 (26, -192), (27, 272), (28, 176), (29, 304), (30, 264), (31, 136),
                 (35, 192), (40, 3), (46, 256)]:
        slots[i] = n % (1 << 64)
    for i, n in [(2, 1), (11, 0), (13, 10000), (36, 28), (38, 500), (41, 0), (42, 1),
                 (43, 10**28), (44, 100000000), (45, 2000)]:
        slots[i] = _number(n, decimal=i not in (2, 11, 36))
    slots[12] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    for i, name in FIELDS.items():
        slots[i] = _pointer(_frame(NAME, _fields(name.encode())), 3)
    return slots


def _calls(wrong=None):
    unit, integer, decimal, qty = bytes([6]), bytes([5, 0]), bytes([5, 1]), bytes([5, 2])
    name, account = bytes([5, 6]), bytes([5, 7])
    health = bytes([1, 5, 0, 0, 0]) + integer + qty * 2 + decimal + integer
    market = bytes([1, 3, 0, 0, 0]) + integer + decimal * 2
    rows = [(1, 80, [6], health, 6), (210, 80, [6], name, 1),
            (275, 96, [6, 6, 2], unit, 1), (387, 64, [6], unit, 1),
            (442, 64, [6, 6], unit, 1), (482, 96, [6], unit, 1),
            (569, 48, [6], unit, 1), (604, 64, [6], unit, 1),
            (645, 144, [6, 6, 2], unit, 1), (976, 48, [6], qty, 1),
            (1033, 192, [6], qty, 1), (1644, 48, [6], decimal, 1),
            (1701, 48, [6], decimal, 1), (1720, 112, [6, 6, 2], unit, 1),
            (1898, 16, [], integer, 1), (1907, 80, [6], account, 1),
            (1974, 64, [6], market, 4), (2095, 80, [6, 7, 7, 2], unit, 1),
            (2226, 128, [6], unit, 1), (2503, 96, [6, 8, 7, 1, 1], unit, 1),
            (2676, 112, [6, 6, 2], unit, 1), (2813, 96, [6, 1], unit, 1),
            (2878, 144, [6, 2], unit, 1)]
    return [_signature(pc, frame, args, (unit if result != unit else qty) if i == wrong else result, width)
            for i, (pc, frame, args, result, width) in enumerate(rows)]


def _margin(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    variants = _vector(b"a", _errors() if declared is None else declared, b"c")
    body = _fields(_fields(b"PortfolioMargin"), b"k", ABI, bytes(8), b"x", b"y", bytes(8),
                   bytes(8), entries, _vector(*(_calls() if calls is None else calls)),
                   bytes(8), variants, b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "margin.portfolio_margin")


def _retained():
    raw = ARTIFACT.read_bytes()
    _, offset, _ = parse(raw)
    return f'⟨"margin.portfolio_margin",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'


class MarginImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginSpec")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_sections_and_bindings(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        self.assertCountEqual(entries, [(name, 4 * pc) for name, pc in PUBLIC.items()])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 3165)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + pc * 4)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"margin.portfolio_margin",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def margin : CodeImage.File := {image}\n" + """
open CodeMarginMachine CodeMarginSpec
#guard paths.all fun p => interpret margin p == some (spec p)
#guard decide (load margin = known)
#guard signatures margin && dataOK margin && decide (errorLiteral margin)
""", ROOT / "formal")

    def test_edges_and_payment_word(self):
        edits = [edge for pc, size, _ in SECTIONS for edge in (pc, pc + size - 1)] + [2182]
        check_bundle(MODEL + f"def margin : CodeImage.File := {_margin(_table(), _words())}\n"
                     + f"def edits : List Nat := {edits}\n" + """
theorem whole : load margin = known := by decide +kernel
example : (CodeImage.text margin).size = 3166 ∧
    (known.sections.flatMap Prod.snd).length = 3165 := by decide +kernel
example : CodeHeader.entries (CodeImage.header margin) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : actions.map Action.mask = [0,0,1,0,1,0,0,0,0,0,0,0,1] ∧
    actions.map Action.width = [5,1,1,1,1,1,1,1,3,1,1,1,1] := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("move_market_collateral",2182,44)] := inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text margin) 2182 = 0x6000002c :=
  (fetched margin 2182 0x6000002c (by rw [whole]; decide +kernel)).2
example : [0,3166].all (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
def bad (pc : Nat) := {margin with raw := margin.raw ^^^ (1 <<< (8*margin.offset+32*pc))}
#guard edits.all fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 0) = known)
#guard signatures margin && dataOK margin && decide (errorLiteral margin)
""", ROOT / "formal")

    def test_exhaustive_host_paths_and_ordered_payments(self):
        check_bundle(MODEL + f"def margin : CodeImage.File := {_margin(_table(), _words())}\n" + """
open CodeMarginMachine CodeMarginSpec
example : paths.length = 82 ∧ paths.Nodup := by decide +kernel
example (a b : Cell) : sameKey a b = true ↔ a = b := sameKey_iff a b
#guard sameKey (key 3) (key 3) && !sameKey (key 3) (key 5) && !sameKey (key 3) (key 3 .market)
#guard sameKey (linked 33) (linked 33) && !sameKey (linked 33) (m 33)
#guard paths.all fun p => interpret margin p == some (spec p)
def payments (p : Path) := ((execute known p).map (fun r =>
  r.log.filter (fun e => match e with | .payment .. => true | _ => false))).getD []
def writes : Event → Bool
  | .write .. => true
  | _ => false
#guard paths.all fun p => match execute known p with
  | some ⟨.aborted table _,log⟩ =>
    table == 17 && log.getLast? == some (.publish (.lit 17)) &&
      log.filter writes == (match p with
        | .deposit (.self true) => fresh
        | .withdraw (.checked c false) => [set 3 4 (.subQ (value 3) .qty),set 6 7 (rating c)]
        | _ => [])
  | some ⟨.returned cells,log⟩ =>
    cells.length == p.action.width &&
      (log.any writes == decide (p.action ∉ [Action.main,.market,.approval,.health,.penalty]))
  | none => false
#guard paths.all fun p => match p with
  | .deposit .opened | .deposit (.added _) =>
    payments p == [.payment 2182 44 [.authority,m 23,m 33,.qty,.raw 0]]
  | .withdraw (.checked _ true) =>
    payments p == [.payment 2182 44 [linked 23,.authority,linked 33,.qty,.raw 0]]
  | .liquidate (.settled e c b true) =>
    payments p == [.payment 2182 44 [linked 23,linked 20,linked 33,taken e c b,.raw 0]]
  | _ => (payments p).isEmpty
#guard (execute known (.deposit .other)).map Result.final == some (.aborted 17 7)
#guard (execute known (.deposit (.self true))).map Result.final == some (.aborted 17 19)
#guard (execute known (.withdraw (.checked .normal false))).map Result.final == some (.aborted 17 13)
#guard (execute known (.lock (.denied false))).map Result.final == some (.aborted 17 16)
#guard (execute known (.approve .short)).map Result.final == some (.aborted 17 17)
#guard (execute known (.configure .high)).map Result.final == some (.aborted 17 18)
#guard (execute known (.liquidate .missing)).map Result.final == some (.aborted 17 15)
""", ROOT / "formal")

    def test_caller_roles_and_callable_abi(self):
        rows = re.findall(r"(kotoage|view) fn (\w+)\(([^)]*)\) authorize\((\w+)\)", SOURCE)
        self.assertCountEqual([(kind, name, " ".join(args.split()).rstrip(","), role)
                               for kind, name, args, role in rows], [
            ("view", "main", "", "anyone"),
            ("kotoage", "register_market", "Name market_id, AssetDefinitionId collateral_asset, AccountId collateral_vault, decimal risk_weight_bps, decimal liquidation_threshold_bps", "Admin"),
            ("kotoage", "set_liquidation_penalty", "Name market_id, decimal penalty_bps", "Admin"),
            ("kotoage", "deposit_collateral", "Name market_id, Name account_key, quantity amount", "AssetOps"),
            ("kotoage", "withdraw_collateral", "Name account_key, quantity amount", "AssetOps"),
            ("kotoage", "approve_exposure", "Name market_id, Name account_key, quantity max_exposure", "AssetOps"),
            ("kotoage", "lock_exposure", "Name market_id, Name account_key, quantity exposure_delta", "Entry"),
            ("kotoage", "release_exposure", "Name market_id, Name account_key, quantity exposure_delta", "Entry"),
            ("kotoage", "liquidate_account", "Name account_key", "AssetOps"),
            ("view", "market_state", "Name market_id", "anyone"),
            ("view", "liquidation_penalty_bps", "Name market_id", "anyone"),
            ("view", "exposure_approval", "Name account_key", "anyone"),
            ("view", "account_health", "Name account_key", "anyone"),
        ])
        entries = []
        for _, name, _, role in rows:
            grant = {"Admin": "true,.admin", "AssetOps": "true,.assetOps",
                     "Entry": "true,.entry", "anyone": "false,.anyone"}[role]
            entries.append(f'⟨"margin.portfolio_margin.{name}",{grant},.none⟩')
        lines = [MODEL, f"def good : CodeImage.File := {_margin()}",
                 f"def grants : List AssetAccess.Entry := [{','.join(entries)}]",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        for i in range(len(calls)):
            lines.append(f"#guard !signatures {_margin(calls=_calls(wrong=i))}")
        lines.append(f"#guard !signatures {_margin(calls=calls + [calls[8]])}")
        lines.append(f"#guard !signatures {_margin(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
open CodeMarginImage (access)
def revoked (a : Action) := grants.filter (fun e => e.name != owner ++ "." ++ a.name)
def inverted := grants.map fun e => {e with mutable := !e.mutable}
#guard actions.all fun a =>
  let other := if a = .approve ∨ a.mask = 1 then AssetAccess.Role.anyone else .assetOps
  let wrong := grants.map fun e => {e with role := other}
  decide (access grants a) && !decide (access (grants ++ grants) a) &&
    !decide (access (revoked a) a) && !decide (access inverted a) && !decide (access wrong a)
""", ROOT / "formal")

    def test_typed_fields_and_literals(self):
        fields = []
        kinds = {"AccountId": (19, ".account"), "int": (9, ".integer"), "decimal": (7, ".decimal"),
                 "AssetDefinitionId": (34, ".asset"), "quantity": (4, ".quantity"), "Name": (0, ".name")}
        for i, name in FIELDS.items():
            value, = re.findall(rf"state StateMap<Name, (\w+)> {name};", SOURCE)
            schema, kind = kinds[value]
            fields.append(f'⟨{i},"{name}",some 0,{schema},{kind}⟩')
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_margin(slots)}",
                 f"example : fields = [{','.join(fields)}] := by decide +kernel",
                 "example : fields.length = 13 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild valid literal envelopes with mismatched schema, field or constant.
        for i in range(len(slots)):
            if i == 17:
                continue
            changed = list(slots)
            if i in (0, 4, 7, 9, 19, 34):
                changed[i] = _tag(7 if i != 19 else 8)
            elif i in FIELDS:
                changed[i] = slots[20 if i != 20 else 1]
            elif i in (2, 11, 12, 13, 36, 38, 41, 42, 43, 44, 45):
                changed[i] = slots[2 if i != 2 else 12]
            else:
                changed[i] += 1
            lines.append(f"#guard !dataOK {_margin(changed)}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_literal_and_declaration(self):
        table = _errors()
        self.assertEqual(len(table), 557)
        wrong = table.replace(_variant(b"SelfTransfer", 19), _variant(b"SelfTransfer", 18))
        renamed = table.replace(b"MarketMissing", b"marketMissing")
        self.assertNotEqual(table, wrong)
        slots = [0] * 17 + [_pointer(_frame(ERROR, table))]
        lines = [MODEL, f"def good : CodeImage.File := {_margin(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declared) in enumerate([(table, wrong), (wrong, table), (renamed, renamed)]):
            bad = _margin([0] * 17 + [_pointer(_frame(ERROR, literal))], declared=declared)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}", f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 17 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
