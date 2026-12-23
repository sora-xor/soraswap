# SPDX-License-Identifier: Apache-2.0
"""Synthetic INPUT_PUBLISH_TLV shuffles before direct asset syscalls."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_header import _header, _flip, artifact
from check_code_flow import image
from test_code_binding import _pointer
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
PUBLISH = 0x600000E0
TRANSFER = (PUBLISH, 0x200F0A00, 0x200A0B00, PUBLISH, 0x200B0A00, 0x200A0C00,
            PUBLISH, 0x200C0A00, 0x200A0D00, PUBLISH, 0x200D0A00, 0x200A0E00,
            PUBLISH, 0x200E0A00, 0x200A0F00)
SUPPLY = (PUBLISH, 0x200D0A00, 0x200A0B00, PUBLISH, 0x200B0A00,
          0x200A0C00, PUBLISH, 0x200C0A00, 0x200A0D00)
REGISTER = (0x34040063, 0x2003001D, 0x20020001, 0x200A0900, PUBLISH, 0x200F0A00,
            0x200A1700, PUBLISH, 0x200E0A00, 0x200A0F00, 0x200B0400, 0x200C0300, 0x200D0200)
SALE = _pointer(b"SALE", tag=6)


def _image(seq, service, literal=SALE):
    header = b""
    if service == 0x20:
        # 99 scalar slots followed by a Blob at literal index 99.
        head = _header().split(b"LTLB")[0]
        start = 16 + 100 * 8
        slots = b"".join(pack("<Q", (1 << 56) + start + i * 8) for i in range(99))
        slots += pack("<Q", start + 99 * 8)
        data = bytes(99 * 8) + literal
        pad = (49 - len(head) - start - len(data)) % 4
        header = head + b"LTLB" + pack("<III", 100, pad, len(data)) + slots + data + bytes(pad)
    raw = header + pack(f"<{len(seq)+1}I", *seq, 0x60000000 + service)
    return f'⟨"sample",{len(raw)},0x{raw[::-1].hex()},{len(header)}⟩'


def _check(lines):
    prelude = ["import SoraSwap.CodePublish", "open SoraSwap.CodePublish SoraSwap.CodeImage",
               "set_option Elab.async false", "set_option maxRecDepth 16384",
               "set_option maxHeartbeats 3000000"]
    check_bundle("\n".join(prelude + lines), ROOT / "formal")


class CodePublishTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePublish")

    def test_registers_and_order(self):
        # Distinct translations per position catch stale pointers and reordering.
        lines = ["def p : Primitives Nat := ⟨(· + 1000),(· + 2000),fun i x => x + 100*(i+1)⟩"]
        for service, seq, log, final in [
            (0x2C, TRANSFER, [10, 11, 12, 13, 14], [110, 211, 312, 413, 514]),
            (0x22, SUPPLY, [10, 11, 12], [110, 211, 312]),
            (0x23, SUPPLY, [10, 11, 12], [110, 211, 312]),
            (0x20, REGISTER, [9, 23], [109, 2099, 1029, 1001, 223]),
        ]:
            site = f"f{service} {len(seq)} {service}"
            lines.extend([
                f"def f{service} : File := {_image(seq, service)}",
                f"example : Verified {site} := verified (by decide +kernel)",
                f"example : (run p id (words {site})).map (fun s => (s.log,frame {service} s.reg)) "
                f"= some ({log},{final}) := by decide +kernel",
            ])
        _check(lines)

    def test_wrong_instruction_or_site(self):
        lines = []
        for service, seq, index, word in [
            (0x2C, TRANSFER, 0, 0x60000050), (0x2C, TRANSFER, 2, 0x200A0C00),
            (0x22, SUPPLY, 4, 0x200C0A00), (0x23, SUPPLY, 8, 0x200A0B00),
            (0x20, REGISTER, 0, 0x34040062), (0x20, REGISTER, 1, 0x2003001C),
            (0x20, REGISTER, 2, 0x20020000), (0x20, REGISTER, 6, 0x200A1800),
        ]:
            changed = (*seq[:index], word, *seq[index+1:])
            lines.append(f"example : check {_image(changed, service)} {len(seq)} {service} "
                         "= false := by decide +kernel")
        lines.extend([
            f"example : check {_image(SUPPLY, 0x23)} 9 0x22 = false := by decide +kernel",
            f"example : check {_image(SUPPLY[1:], 0x22)} 8 0x22 = false := by decide +kernel",
            f"example : check {_image((), 0xA9)} 0 0xa9 = false := by decide +kernel",
        ])
        _check(lines)

    def test_observer_across_transfer_sites(self):
        build_lean_modules("SoraSwap.CodeIsolation")
        words = (*TRANSFER, 0x6000002C, 0x48000100)
        before = image(0, "fixture.one", artifact(pack(f"<{len(words)}I", *words)))
        after = image(1, "fixture.two", artifact(pack(f"<{1+len(words)}I", 0x20100100, *words)))
        lines = [
            "import SoraSwap.CodeIsolation",
            "open SoraSwap CodeImage CodeIsolation",
            before.source, after.source,
            "def x : CodePolicy.Loaded := ⟨raw0,roots0,certified0⟩",
            "def y : CodePolicy.Loaded := ⟨raw1,roots1,certified1⟩",
            "def ctx (qty other : Nat) : Context Nat Nat :=",
            "  ⟨⟨id,id,fun _ v => v⟩, fun i => if i = 13 then qty else if i = 9 then other else i,id⟩",
            "theorem stable (qty other : Nat) : Keeps (ctx qty other) 44 := fun _ _ _ => rfl",
            "example : observe x 15 44 (ctx 42 9) = observe y 16 44 (ctx 42 99) := by",
            "  apply (CodeIsolation.exact (x := x) (y := y) (pc := 15) (q := 16) (CodePublish.verified (by decide +kernel))",
            "    (CodePublish.verified (by decide +kernel)) (by intro h; contradiction)",
            "    (stable 42 9) (stable 42 99)).mpr",
            "  rfl",
            "example : observe x 15 44 (ctx 42 9) ≠ observe y 16 44 (ctx 43 9) := by decide +kernel",
        ]
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_sale_literal(self):
        lines = []
        for i, blob in enumerate((_pointer(b"SELL", 6), _pointer(b"SALE", 9), _flip(SALE, -2), _pointer(b"SAL", 6))):
            lines.extend([
                f"def f{i} : File := {_image(REGISTER, 0x20, blob)}",
                f"example : layout f{i} = true ∧ check f{i} 13 0x20 = false := by decide +kernel",
            ])
        _check(lines)


if __name__ == "__main__":
    unittest.main()
