# SPDX-License-Identifier: Apache-2.0
"""Initializer entry, custody account write and trigger permission grant."""
import json
from pathlib import Path
import re
from struct import unpack_from
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import _frame, _pointer
from test_code_escrow_image import ARTIFACT, PUBLIC, SOURCE, _calls, _errors, _table, _words
from test_code_header import ABI, _fields, _header, _row
from test_code_pool_inverse import _signature
from test_code_route_record import _image, _vector
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
PC = 1193
WORDS = (
    0x201F1FD0, 0x311F0C08, 0x311F1710, 0x311F1818, 0x201B0A00, 0x30181B00,
    0x311F1820, 0x340A000F, 0x200B1F20, 0x200C0001, 0x62010035, 0x200B0A00,
    0x340A0016, 0x60000051, 0x600000A4, 0x20180A00, 0x200A1800, 0x340B001E,
    0x600000E0, 0x200C0A00, 0x200A0B00, 0x600000E0, 0x200B0A00, 0x200A0C00,
    0x60000034, 0x20160000, 0x301D1F08, 0x311D1600, 0x200A1D00, 0x350B0001,
    0x30171F10, 0x30181F18, 0x201F1F30, 0x48000100,
)
JSON = bytes.fromhex("db404a728cd8c93f7e44a888133f6719")
PERMISSION = b'{"name":"CanExecuteTrigger","payload":{"trigger":"soraswap_escrow_settle"}}'
SIGNATURE = _signature(PC, 48, [7], b"\x06")
MODEL = """
import SoraSwap.CodeEscrowInit
open SoraSwap
open CodeEscrowInit (checkFile)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
def expected : List CodeEscrowMachine.Event :=
  [.write (.lit 22) (.encoded 15 .taker),.publish .authority,.publish (.lit 30)]
def change (f : CodeImage.File) (pc delta : Nat) :=
  {f with raw := f.raw ^^^ (delta <<< (8*f.offset + 32*pc))}
"""


def _permission(text=PERMISSION, *, schema=JSON, flags=2, tag=4):
    return _pointer(_frame(schema, _fields(_fields(text)), flags), tag)


def _initializer(*, name=b"hajimari", address=4 * PC, signature=SIGNATURE, literal=_permission()):
    # Include the initializer in both metadata tables while retaining all
    # the writer, view and helper words of the ordinary synthetic image.
    entries = [_row(k.encode(), pc * 4) for k, pc in PUBLIC.items()]
    if name is not None:
        entries.insert(0, _row(name, address))
    calls = _calls()
    if signature is not None:
        calls.insert(6, signature)
    variants = _vector(_errors(), b"a", b"b")
    body = _fields(_fields(b"ConditionalEscrow"), b"k", ABI, bytes(8), b"x", b"y", bytes(8),
                   bytes(8), _vector(*entries), _vector(*calls), bytes(8), variants, b"x", b"y")
    slots = _table()
    slots[30] = literal
    code = _words()
    assert len(WORDS) == 34 and not any(code[PC:PC + len(WORDS)])
    code[PC:PC + len(WORDS)] = WORDS
    image = _image(_header(body).split(b"LTLB")[0], slots, code, pc=0)
    return image.replace("dlmm.dlmm_router", "escrow.conditional_escrow")


class EscrowInitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowInit")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained ConditionalEscrow image")
    def test_retained_initializer_matches_custody_and_trigger_grant(self):
        raw = ARTIFACT.read_bytes()
        _, offset, entries = parse(raw)
        self.assertIn(("hajimari", 4 * PC), entries)
        self.assertEqual(unpack_from("<34I", raw, offset + 4 * PC), WORDS)
        self.assertEqual(WORDS[1217 - PC], 0x60000034)
        base = raw.index(b"LTLB")
        lo, hi = unpack_from("<QQ", raw, base + 16 + 8 * 30)
        self.assertEqual(raw[base + lo:base + hi], _permission())
        self.assertIn(SIGNATURE, raw[:base])
        image = f'⟨"escrow.conditional_escrow",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        check_bundle(MODEL + f"def image : CodeImage.File := {image}\n" + """
#guard checkFile image
#guard CodeEscrowInit.trace image == some expected
""", ROOT / "formal")

    def test_every_word_and_grant_operand_is_bound(self):
        self.assertRegex(SOURCE, r"hajimari\(AccountId escrow_account\)\s*\{\s*"
                                 r"EscrowContractId = escrow_account;\s*ledger::permission::grant\(\s*"
                                 r"account: context::authority\(\),")
        encoded, = re.findall(r'permission: Json::parse\(("(?:\\.|[^"])*")\)', SOURCE)
        self.assertEqual(json.loads(encoded).encode(), PERMISSION)
        check_bundle(MODEL + f"def image : CodeImage.File := {_initializer()}\n" + """
#guard checkFile image && CodeEscrowInit.trace image == some expected
#guard (List.range 34).all fun i => !checkFile (change image (1193 + i) 1)
#guard CodeFlow.fetch (CodeImage.text image) 1217 == 0x60000034
example : CodeEscrowInit.Checked image :=
  CodeEscrowInit.checked (by decide +kernel)
def runImage (file : CodeImage.File) :=
  CodeEscrowInit.run (CodeFillBlocks.slice file 1193 34)
#guard runImage image == some (expected,.authority,.lit 30)
#guard runImage (change image 1216 0x700) == some (expected,.lit 30,.lit 30)
#guard runImage (change image 1215 0x600) == some (expected,.authority,.authority)
-- Corrupt the account operand, the permission operand, or the syscall.
#guard [(1216,0x700),(1215,0x600),(1217,1),(1210,1),(1226,1)].all fun (pc,delta) =>
  (CodeEscrowInit.trace (change image pc delta)).isNone
-- Relocate GRANT by one word while preserving the two published operands.
def swapped := change (change image 1217 (0x60000034 ^^^ 0x20160000))
  1218 (0x60000034 ^^^ 0x20160000)
#guard !checkFile swapped && (runImage swapped).isNone
""", ROOT / "formal")

    def test_entry_and_initializer_shape_are_independent_requirements(self):
        variants = [
            dict(name=None), dict(name=b"hajimarx"), dict(address=4 * (PC + 1)),
            dict(address=4 * (PC - 1)), dict(signature=None),
            dict(signature=_signature(PC + 1, 48, [7], b"\x06")),
            dict(signature=_signature(PC, 40, [7], b"\x06")),
            dict(signature=_signature(PC, 48, [], b"\x06")),
            dict(signature=_signature(PC, 48, [7, 7], b"\x06")),
            dict(signature=_signature(PC, 48, [8], b"\x06")),
            dict(signature=_signature(PC, 48, [7], b"\x05\x07")),
            dict(signature=_signature(PC, 48, [7], b"", 0)),
        ]
        lines = [MODEL]
        for index, variant in enumerate(variants):
            lines.append(f"def image{index} : CodeImage.File := {_initializer(**variant)}")
            lines.append(f"#guard !checkFile image{index}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_json_name_target_frame_and_digest(self):
        # Recompute the frame checksums for semantically different literals.
        literals = [
            0, _permission(PERMISSION.replace(b"CanExecuteTrigger", b"CanExecuteTriggex")),
            _permission(PERMISSION.replace(b"escrow_settle", b"escrow_cancel")),
            _permission(PERMISSION + b" "), _permission(schema=bytes(16)),
            _permission(flags=0), _permission(tag=3),
            _pointer(_frame(JSON, _fields(PERMISSION)), 4),
        ]
        lines = [MODEL, f"def image : CodeImage.File := {_initializer()}"]
        for index, literal in enumerate(literals):
            lines.append(f"def image{index} : CodeImage.File := {_initializer(literal=literal)}")
            lines.append(f"#guard !checkFile image{index}")
        check_bundle("\n".join(lines) + """
open CodeBinding (descriptor start finish)
def corrupt (pos : Nat) := {image with raw := image.raw ^^^ (1 <<< (8 * pos))}
#guard [descriptor image 30+7,start image 30+2,start image 30+6,
  start image 30+38,finish image 30-1].all fun pos => !checkFile (corrupt pos)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
