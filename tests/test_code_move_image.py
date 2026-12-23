# SPDX-License-Identifier: Apache-2.0
"""Kernel checks of synthetic transfer helpers, trap stubs and typed error tables."""
from pathlib import Path
import re
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _tag
from test_code_binding import _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_route_record import INTEGER, NAME, _call, _image, _vector
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
ERROR = bytes.fromhex("5b180e67ce29ea5100af757f1a14a555")
QUANTITY = bytes.fromhex("e4769984c81ce0e8b678f2eb06274ee3")
TRAP = [0x600000E0, 0x200C0000, 0x200D0000, 0x200E0000, 0x200F0000, 0x60000004]
MODEL = """
import SoraSwap.CodeMoveImage
open SoraSwap
open CodeMoveImage (check verified fetched)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def flipWord (f : CodeImage.File) (pc : Nat) : CodeImage.File :=
  {f with raw := f.raw ^^^ (1 <<< (8 * f.offset + 32 * pc))}
"""


def _words(name):
    source = (ROOT / "formal/SoraSwap/CodeMoveBlocks.lean").read_text()
    words, = re.findall(rf"^def {name}Words : List Nat :=\s*\[([^\]]+)\]$", source, re.M)
    return [int(word, 16) for word in words.split(",")]


def _variant(name=b"SelfTransfer", code=19, width=4):
    return _fields(_fields(name), code.to_bytes(width, "little"))


def _error(*variants, identity=b"OperatorRegistry::OperatorError"):
    return _fields(_fields(identity), _vector(*variants))


def _file(owner, slots, code=(), calls=(), errors=()):
    body = _fields(_fields(b"Test"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   _vector(_row(b"main", 0)), _vector(*calls), bytes(8), _vector(*errors), b"x", b"y")
    image = _image(_header(body).split(b"LTLB")[0], slots, code, pc=0)
    return image.replace("dlmm.dlmm_router", owner)


def _operators():
    words = [0] * 1314 + _words("operators")
    words[246:252] = TRAP
    row = _error(_variant(b"Other", 1), _variant())
    return _file("operators.registry", [1, 0, _pointer(_frame(ERROR, row))], words,
                 [_call(1314, 80, [7, 7, 8, 2])], [row])


def _seed(count=1, quantity=bytes(5), args=(7, 7, 8, 2)):
    slots = [0] * 20
    slots[3], slots[19] = count, _pointer(_frame(QUANTITY, quantity, 0), 16)
    return _file("launchpad.liquidity_executor", slots, [0] * 466 + _words("seed"),
                 [_call(466, 64, args)])


class MoveImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMoveImage")

    def test_helper_and_abort_stub(self):
        check_bundle(MODEL + f"def good : CodeImage.File := {_operators()}\n" + """
theorem valid : CodeMoveImage.Verified good .operators := verified (by decide +kernel)
example : CodeFlow.fetch (CodeImage.text good) 1363 = 0x6000002c :=
  (fetched valid (i := 49) (by decide)).2
example : CodeMoveBlocks.exitCode good .operators = CodeMoveBlocks.trap := valid.failure
example : CodeMoveError.bound good .operators := valid.errors (by decide)
example : check {good with owner := "operators.other"} .operators = false ∧
    check {good with size := good.size - 4} .operators = false ∧
    check (flipWord good 1363) .operators = false ∧ check (flipWord good 251) .operators = false := by
  decide +kernel
-- Independently perturb the trap entry, guard, variant, transfer and return.
example : [246,251,1336,1338,1341,1363,1377].all
    (fun pc => !CodeMoveBlocks.check (flipWord good pc) .operators) = true := by decide +kernel
-- Preserve the declaration while changing the literal payload digest.
def corrupt := {good with raw := good.raw ^^^
  (1 <<< (8 * (CodeBinding.finish good 2 - 1)))}
example : CodeMoveBlocks.check corrupt .operators = true ∧
    CodeMoveError.check corrupt .operators = false := by decide +kernel
""", ROOT / "formal")

    def test_seed_continuation_and_call_signature(self):
        lines = [MODEL, f"def good : CodeImage.File := {_seed()}",
                 f"def count : CodeImage.File := {_seed(count=2)}",
                 f"def changed : CodeImage.File := {_seed(quantity=pack('<IBB', 1, 1, 0))}",
                 f"def swapped : CodeImage.File := {_seed(args=(7, 7, 2, 8))}"]
        check_bundle("\n".join(lines) + """
example : CodeMoveImage.Verified good .seed := verified (by decide +kernel)
example : CodeMoveBlocks.exitCode good .seed = [] ∧
    check (flipWord good 0) .seed = true ∧
    check (flipWord good 508) .seed = false ∧
    check (flipWord good 530) .seed = false := by decide +kernel
example : check count .seed = false ∧
    CodeMoveImage.numbers changed .seed = false ∧ check changed .seed = false ∧
    CodeMoveImage.abi swapped .seed = false ∧ check swapped .seed = false := by decide +kernel
""", ROOT / "formal")

    def test_framed_error_and_exactly_one_variant(self):
        row = _error(_variant())
        wrong = _error(_variant(code=20))
        lines = [MODEL]
        # Recompute both hashes on malformed variants to isolate semantic checks.
        for i, (literal, metadata) in enumerate([
            (row, [row]), (row, []), (row, [wrong]), (row, [row, row]),
            (wrong, [wrong]), (_error(_variant(width=8)), None),
            (_error(_variant(), _variant()), None),
            (_error(_variant(), _variant(name=b"Other")), None),
            (_error(_variant(), _variant(code=20)), None),
            (_error(_variant(), identity=b"Other::OperatorError"), None),
        ]):
            fixture = _file("operators.registry", [1, 0, _pointer(_frame(ERROR, literal))],
                            errors=[literal] if metadata is None else metadata)
            lines += [f"def image{i} : CodeImage.File := {fixture}",
                      f"example : CodeMoveError.check image{i} .operators = "
                      f"{'true' if i == 0 else 'false'} := by decide +kernel"]
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_perps_literals_and_margin_bindings(self):
        slots = [0] * 190
        slots[0] = _pointer(_frame(INTEGER, bytes(4), 0), 17)
        slots[15] = 1627965731
        slots[189] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
        margin = [0] * 35
        margin[0], margin[34] = _tag(12), _tag(8)
        margin[23] = _pointer(_frame(NAME, _fields(b"MarketCollateralVault")), 3)
        margin[33] = _pointer(_frame(NAME, _fields(b"MarketCollateralAsset")), 3)
        lines = [MODEL]
        for kind, owner, table, test, changes in [
            ("perps", "perps.perps_engine", slots, "numbers",
             [(0, slots[189]), (15, 19), (189, slots[0])]),
            ("margin", "margin.portfolio_margin", margin, "data",
             [(0, _tag(0)), (23, margin[33]), (33, margin[23]), (34, _tag(7))]),
        ]:
            lines += [f"def {kind} : CodeImage.File := {_file(owner, table)}",
                      f"example : CodeMoveImage.{test} {kind} .{kind} = true := by decide +kernel"]
            for index, change in changes:
                altered = list(table)
                altered[index] = change
                lines += [f"def {kind}{index} : CodeImage.File := {_file(owner, altered)}",
                          f"example : CodeMoveImage.{test} {kind}{index} .{kind} = false "
                          ":= by decide +kernel"]
        check_bundle("\n".join(lines), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
