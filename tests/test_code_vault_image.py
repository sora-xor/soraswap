# SPDX-License-Identifier: Apache-2.0
"""VaultManager callable, directory, typed state and error-table regression checks."""
from pathlib import Path
import re
from struct import pack, unpack_from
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
ARTIFACT = ROOT / "artifacts/baseline/vaults/manager.to"
# The retained source of this retired image. See formal/baseline/README.md.
SOURCE = (ROOT / "formal/baseline/manager.ko").read_text()
SECTIONS = [(1, 35, "exists"), (36, 6, "abort"), (42, 586, "claim"),
            (765, 376, "deposit"), (1607, 110, "delay"), (2197, 568, "request")]
PUBLIC = {"deposit": 765, "request_redeem": 2197, "claim_redeem": 42}
MAPS = {1: "VaultOwner", 7: "RequestOwner", 9: "RequestStatus", 12: "RequestClaimSlot",
        13: "RequestVault", 14: "RequestShares", 16: "VaultUnderlyingAsset",
        18: "VaultCustodyAccount", 19: "VaultPendingAssets", 32: "VaultShareAsset",
        33: "VaultTotalAssets", 34: "VaultTotalShares", 39: "RequestByIndex",
        40: "VaultAsyncRedeem", 41: "VaultRedeemDelaySlots"}
MODEL = """
import SoraSwap.CodeVaultImage
open SoraSwap CodeVaultBlocks CodeVaultABI
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""


def _words():
    # Assemble the six disjoint slices. Other routines are intentionally omitted.
    src = (ROOT / "formal/SoraSwap/CodeVaultBlocks.lean").read_text()
    code = [0] * 2765
    for pc, size, name in SECTIONS:
        if name == "abort":
            words = TRAP
        else:
            body, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", src, re.M)
            words = [int(w, 16) for w in body.split(",")]
        assert len(words) == size
        code[pc:pc + size] = words
    return code


def _errors():
    enum, = re.findall(r"error enum VaultError\s*\{([^}]+)\}", SOURCE)
    rows = re.findall(r"(\w+)\s*=\s*(\d+),", enum)
    assert len(rows) == 22
    return _error(*(_variant(name.encode(), int(n)) for name, n in rows),
                  identity=b"VaultManager::VaultError")


def _table():
    slots = [0] * 47
    for idx, tag in [(0, 12), (8, 7), (10, 0), (15, 2), (17, 8)]:
        slots[idx] = _tag(tag)
    slots[2] = _pointer(_frame(ERROR, _errors()))
    for i, n in [(3, 1), (4, (1 << 64) - 144), (5, 256), (6, 128), (21, 144), (31, 136)]:
        slots[i] = n
    for i, n in [(11, 1), (20, 2), (22, 0), (23, 3), (46, 28)]:
        slots[i] = _number(n)
    slots[24] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    slots[45] = _number(1, True)
    for i, name in MAPS.items():
        slots[i] = _pointer(_frame(NAME, _fields(name.encode())), 3)
    slots[35] = _path("NextRequestIndex")
    return slots


def _source_fields():
    kinds = {"AccountId": (8, ".account"), "int": (10, ".integer"), "Name": (0, ".name"),
             "AssetDefinitionId": (17, ".asset"), "quantity": (15, ".quantity")}
    fields = []
    for i, name in sorted({**MAPS, 35: "NextRequestIndex"}.items()):
        if i == 35:
            value, = re.findall(rf"state (\w+) {name};", SOURCE)
            key = "none"
        else:
            (role, value), = re.findall(rf"state StateMap<(\w+), (\w+)> {name};", SOURCE)
            key = f"some {kinds[role][0]}"
        schema, kind = kinds[value]
        fields.append(f'⟨{i},"{name}",{key},{schema},{kind}⟩')
    return "[" + ",".join(fields) + "]"


def _calls():
    unit = bytes([6])
    return [_signature(1, 48, [6], unit), _signature(42, 144, [6], unit),
            _signature(765, 144, [6, 2], unit), _signature(1607, 48, [6], bytes([5, 0])),
            _signature(2197, 128, [6, 6, 2], unit)]


def _vault(items=(), code=(), *, calls=None, declared=None):
    entries = _vector(*(_row(name.encode(), pc * 4) for name, pc in PUBLIC.items()))
    body = _fields(_fields(b"VaultManager"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   entries, _vector(*(_calls() if calls is None else calls)), bytes(8),
                   _vector(b"a", b"b", _errors() if declared is None else declared), b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], items, code, pc=0)
    return image.replace("dlmm.dlmm_router", "vaults.manager")


class VaultImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeVaultImage")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained VaultManager image")
    def test_retained_entries_words_and_literals(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        for name, pc in PUBLIC.items():
            self.assertEqual([addr for method, addr in entries if method == name], [4 * pc])
        code = _words()
        self.assertEqual(sum(size for _, size, _ in SECTIONS), 1681)
        for pc, size, name in SECTIONS:
            with self.subTest(section=name):
                actual = unpack_from(f"<{size}I", raw, offset + 4 * pc)
                self.assertEqual(actual, tuple(code[pc:pc + size]))
        image = f'⟨"vaults.manager",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def manager : CodeImage.File := {image}\n" + """
#guard decide (load manager = known)
#guard signatures manager && dataOK manager && decide (errorLiteral manager)
""", ROOT / "formal")

    def test_program_boundaries_and_catalog(self):
        check_bundle(MODEL + f"def manager : CodeImage.File := {_vault(_table(), _words())}\n" + """
theorem whole : load manager = known := by decide +kernel
example : (CodeImage.text manager).size = 2765 ∧
    (known.sections.flatMap Prod.snd).length = 1681 := by decide +kernel
example : actions.map (fun a => (a.name,a.entry,a.mask)) =
    [("deposit",765,3),("request_redeem",2197,4),("claim_redeem",42,1)] := by decide +kernel
example : CodeHeader.entries (CodeImage.header manager) =
    actions.map (fun a => (a.name,4*a.entry)) := by decide +kernel
example : (CodeCatalog.book.filter (fun c => c.owner == owner)).map
    (fun c => (c.method,c.pc,CodePolicy.number c.op)) =
    [("claim_redeem",434,44),("deposit",951,44),("deposit",967,34),("request_redeem",2419,35)] :=
  inventory.2.2.1
example : CodeFlow.fetch (CodeImage.text manager) 2419 = 0x60000023 :=
  (fetched manager 2419 0x60000023 (by rw [whole]; decide +kernel)).2
example : [0,628,764,1141,1606,1717,2196,2765].all
    (fun pc => (known.fetch pc).isNone) = true := by decide +kernel
-- Alter both edges of every interval, then the four asset instructions.
def bad (pc : Nat) := {manager with raw := manager.raw ^^^ (1 <<< (8*manager.offset + 32*pc))}
#guard [1,35,36,41,42,627,765,1140,1607,1716,2197,2764,434,951,967,2419].all
  fun pc => decide (load (bad pc) ≠ known)
#guard decide (load (bad 628) = known)
""", ROOT / "formal")

    def test_source_roles_and_callable_shapes(self):
        public = re.findall(r"kotoage fn (\w+)\(([^)]+)\) authorize\(AssetOps\)", SOURCE)
        self.assertEqual(public, [("deposit", "Name vault_id, quantity amount"),
                                  ("request_redeem", "Name vault_id, Name request_id, quantity shares"),
                                  ("claim_redeem", "Name request_id")])
        lines = [MODEL, f"def good : CodeImage.File := {_vault()}",
                 "example : signatures good = true := by decide +kernel"]
        calls = _calls()
        for i, replacement in enumerate([
            _signature(1, 48, [0], bytes([6])), _signature(42, 128, [6], bytes([6])),
            _signature(765, 144, [2, 6], bytes([6])), _signature(1607, 48, [6], bytes([6])),
            _signature(2197, 128, [6, 2], bytes([6])),
        ]):
            edit = list(calls)
            edit[i] = replacement
            lines.append(f"#guard !signatures {_vault(calls=edit)}")
        lines.append(f"#guard !signatures {_vault(calls=calls + [calls[2]])}")
        lines.append(f"#guard !signatures {_vault(calls=calls[:-1])}")
        check_bundle("\n".join(lines) + """
def grants : List AssetAccess.Entry :=
  [⟨"vaults.manager.deposit",true,.assetOps,.none⟩,
   ⟨"vaults.manager.request_redeem",true,.assetOps,.none⟩,
   ⟨"vaults.manager.claim_redeem",true,.assetOps,.none⟩]
example : actions.all (fun m => decide (CodeVaultImage.access grants m)) = true ∧
    ¬ CodeVaultImage.access (grants ++ grants) .deposit ∧
    ¬ CodeVaultImage.access [⟨"vaults.manager.claim_redeem",true,.entry,.none⟩] .claim ∧
    ¬ CodeVaultImage.access [⟨"vaults.manager.request_redeem",false,.assetOps,.none⟩] .request :=
  by decide +kernel
""", ROOT / "formal")

    def test_state_keys_schemas_and_scalars(self):
        slots = _table()
        lines = [MODEL, f"def good : CodeImage.File := {_vault(slots)}",
                 f"example : fields = {_source_fields()} := by decide +kernel",
                 "example : fields.length = 16 ∧ dataOK good = true := by decide +kernel",
                 '#guard !dataOK {good with owner := "other"}']
        # Rebuild the envelopes after swaps to isolate type and value checks.
        for i, replacement, pos in [(0, _tag(0), 0), (8, _tag(8), 1), (10, _tag(12), 13),
                                    (15, _tag(1), 5), (17, _tag(7), 6), (7, slots[1], 1),
                                    (9, slots[12], 2), (32, slots[16], 9), (33, slots[34], 10),
                                    (35, _path("VaultLifecycleCursor"), 12),
                                    (39, _path("RequestByIndex"), 13), (40, slots[41], 14)]:
            changed = list(slots)
            changed[i] = replacement
            lines.append(f"#guard !decide (typed {_vault(changed)} fields[{pos}])")
        for i, replacement in [(11, slots[20]), (22, slots[24]), (23, slots[20]), (45, slots[11]),
                               (46, _number(27)), (4, (1 << 64) - 128), (31, 128)]:
            changed = list(slots)
            changed[i] = replacement
            lines.append(f"def bad{i} : CodeImage.File := {_vault(changed)}")
            if i in (4, 31):
                lines.append(f"#guard !constants.all fun p => CodeBinding.scalar bad{i} p.1 == some p.2")
            else:
                lines.append(f"#guard !numbers.all fun p => decide (CodeQuoteLiterals.numeric bad{i} p.1 p.2)")
        lines.append("#guard !dataOK bad46 && !dataOK bad4")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_variants_declaration_and_digest(self):
        row = _errors()
        self.assertEqual(len(row), 587)
        code = row.replace(_variant(b"ClaimNotReady", 19), _variant(b"ClaimNotReady", 18))
        name = row.replace(b"InvalidDeposit", b"invalidDeposit")
        self.assertNotEqual(row, code)
        slots = [0, 0, _pointer(_frame(ERROR, row))]
        lines = [MODEL, f"def good : CodeImage.File := {_vault(slots)}",
                 "example : declared good = true := by decide +kernel",
                 "#guard decide (errorLiteral good)"]
        for i, (literal, declaration) in enumerate([(row, code), (code, row), (name, name)]):
            bad = _vault([0, 0, _pointer(_frame(ERROR, literal))], declared=declaration)
            lines.extend([f"def bad{i} : CodeImage.File := {bad}",
                          f"#guard !decide (errorLiteral bad{i})"])
        check_bundle("\n".join(lines) + """
example : declared bad0 = false ∧ declared bad1 = true ∧ declared bad2 = false := by decide +kernel
def corrupt := {good with raw := good.raw ^^^ (1 <<< (8 * (CodeBinding.finish good 2 - 1)))}
#guard declared corrupt && !decide (errorLiteral corrupt)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
