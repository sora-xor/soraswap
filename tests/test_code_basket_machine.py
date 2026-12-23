# SPDX-License-Identifier: Apache-2.0
"""N3x authorization, conditional transfers and one-word state updates."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBasketTable
open SoraSwap SoraSwap.CodeBasketMachine
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
"""

NOOP = 0x201E1E00
ABORT = 0x60000004
TRANSFER = 0x6000002C


def _load(key, tag, register):
    # Read the path, unpack with a KSV1 descriptor, load the payload word.
    return [0x340A0000 + key, 0x60000050, 0x200B0A00, 0x340A0000 + tag,
            0x62010036, 0x30000A08 + (register << 16)]


def _save(key, tag, offset):
    return [0x340A0000 + tag, 0x200B1F00 + offset, 0x200C0001, 0x62010035,
            0x200B0A00, 0x340A0000 + key, 0x60000051]


def _return(frame, register=0):
    # r20 holds the output table. Void entrypoints must store immediate zero.
    return [0x31140000 + (register << 8), 0x200A1400, 0x200B0001,
            0x201F1F00 + frame, 0x48000100]


def _call(pc, target):
    return 0x46010000 + (target - pc) % 65536


def _check(pc, words, malformed, changed, expected=None):
    if expected is None:
        expected = f"CodeBasketTable.program {pc}"
    lines = [f"def expected : Option Path := some ({expected})"]
    cases = [("good", {}, "expected")]
    cases.extend((name, patch, "none") for name, patch in malformed.items())
    cases.extend((name, patch, "changed") for name, patch in changed.items())
    for name, patch, result in cases:
        stream = list(words)
        for index, word in patch.items():
            stream[index] = word
        value = sum(word << (32 * i) for i, word in enumerate(stream))
        lines.append(f'def {name} : CodeImage.File := ⟨"sample",{4 * (pc + len(stream))},'
                     f'{value:#x} <<< {32 * pc},0⟩')
        term = f"CodeBasketTable.read {name} {pc}"
        claim = (f"{term} ≠ none ∧ {term} ≠ expected" if result == "changed"
                 else f"{term} = {result}")
        lines.append(f"example : {claim} := by decide +kernel")
    check_bundle(MODEL + "\n".join(lines), ROOT / "formal")


class CodeBasketMachineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBasketTable")

    def test_vault_exclusion(self):
        words = [
            0x201F1FD0, 0x20140C00, 0x30150A00, *_load(9, 10, 10),
            0x200B1500, 0x6000005F, 0x23160A01, 0x23131601, 0x41130006,
            *_return(48), ABORT,
        ]
        _check(63, words, {
            "badAccountTag": {6: 0x340A0017},
            "badArgument": {2: 0x30150A08},
            "clobberSaved": {12: 0x23171601, 13: 0x41170006},
            "nonzeroReturn": {14: 0x31141500},
            "brokenAbort": {-1: 0x49000000},
        }, {
            "testOwner": {3: 0x340A000B},
            "allowVaultOnly": {13: 0x40130006},
        })

    def test_owner_authority(self):
        words = [
            0x201F1FD0, 0x20140C00, 0x600000A4, 0x20150A00, *_load(11, 10, 11),
            0x200A1500, 0x6000005F, 0x400A0006, *_return(48), ABORT,
        ]
        _check(100, words, {
            "missingAuthority": {2: NOOP},
            "rawAccount": {8: NOOP},
            "unknownKey": {4: 0x340A0017},
        }, {
            "testVault": {4: 0x340A0009},
            "rejectOwner": {12: 0x410A0006},
        })

    def test_tolerance_calls_signed_limits_and_store(self):
        setup = [0x200A0000, 0x200B0000, 0x200C1F18, 0x200D0001]
        words = [
            0x201F1FB0, 0x311F0100, 0x311F0C08, 0x30140A00, 0x311F1410,
            *([NOOP] * 4), *setup, _call(3087, 26), *setup, _call(3092, 100),
            0x300A1F10, 0x340B0037, 0x6201010F, 0x400A001A,  # signed lower bound
            0x300A1F10, 0x340B003B, 0x6201010D, 0x400A0016,  # signed upper bound
            *([NOOP] * 7), *_save(66, 5, 16), 0x30011F00, 0x30141F08,
            *_return(80), ABORT,
        ]
        _check(3074, words, {
            "wrongOwnerArity": {15: 0x200B0001},
            "unsignedZero": {20: 0x340B0014},
            "wrongSchema": {34: 0x340A0003},
            "quantityKey": {39: 0x340A0021},
            "multiword": {36: 0x200C0002},
            "unaligned": {35: 0x200B1F11},
            "wrongCopy": {38: 0x200C0A00},
            "missingWrite": {40: NOOP},
        }, {
            "ownerTwice": {13: _call(3087, 100)},
            "zeroMaximum": {24: 0x340B0037},
            "invertedMaximum": {26: 0x410A0016},
            "overwriteMintRate": {39: 0x340A0032},
        })

    def test_claim_reads_then_clears_before_optional_transfers(self):
        # Match the three helper calls and every event PC in the claim table.
        # Store the pre-clear fees in r16..18 and the sum in r19.
        setup = [0x200A0000, 0x200B0000, 0x200C1F18, 0x200D0001]
        words = [
            0x201F1F90, 0x311F0100, 0x311F0C08, 0x30140A00, 0x311F1410,
            *([NOOP] * 8), *setup, _call(597, 26), *setup, _call(602, 100),
            NOOP, 0x200A1F10, 0x200B0001, 0x200C1F18, 0x200D0001, _call(608, 63),
            0x30141F08, 0x30151F10,
            *_load(30, 3, 16), *_load(31, 3, 17), *_load(32, 3, 18),
            0x200A1000, 0x200B1100, 0x62010143, 0x200B1200, 0x62010143, 0x20130A00,
            0x340B0014, 0x6201014E, 0x410A0002, ABORT, *_load(9, 10, 22),
            0x34190014, 0x311F1928, NOOP,
            *_save(30, 3, 40), NOOP, NOOP, *_save(31, 3, 40), NOOP, NOOP, *_save(32, 3, 40),
        ]
        for i, pc in enumerate([711, 750, 789]):
            words.extend([NOOP] * (pc - 580 - 15 - len(words)))
            fee = (16 + i) << 8
            words.extend([
                *_load(24 + i, 23, 25),
                0x200A0000 + fee, 0x340B0014, 0x6201014E, 0x400A0007,
                0x200A1600, 0x200B1500, 0x200C1900, 0x200D0000 + fee, 0x200E0000, TRANSFER,
            ])
        words.extend([0x30011F00, *_return(112, 19)])
        _check(580, words, {
            "integerClear": {65: 0x34190037},
            "sameReserveTwice": {82: 0x340A001E},
            "readAfterClear": {93: 0x340A001F, 94: 0x60000050},
            "mixedGuardAndTransfer": {129: 0x200D1100},
            "nonzeroScope": {130: 0x200E0001},
        }, {
            "wrongAsset": {116: 0x340A0019},
        })

    def test_branch_joins_and_supply_effects(self):
        check_bundle(MODEL + """
open SoraSwap.CodeQuoteIR (Expr State)
def qty := Expr.result 222 0
def positive := Expr.lt (.num 0) qty
def payout := Event.move 309 (.field 9) actor (.field 24) qty
def tailEvents : Path := [.save 410 27 (.sub (.field 27) qty),.done qty]

-- A skip is valid only for a strictly positive transfer of the tested
-- quantity. The two paths must agree on every subsequent effect.
example : join positive (payout :: tailEvents) tailEvents =
    some (.send 309 (.field 9) actor (.field 24) qty :: tailEvents) := by decide +kernel
example : join positive tailEvents (payout :: tailEvents) = none := by decide +kernel
example : join (.le (.num 0) qty) (payout :: tailEvents) tailEvents = none := by decide +kernel
example : join positive (payout :: tailEvents) [.done qty] = none := by decide +kernel
example : join positive [.mint 1031 actor (.field 22) qty,.done qty] [.done qty] =
    none := by decide +kernel
example : join positive [.abort] [.abort] = some [.abort] := by decide +kernel

def operands (q : Expr) : State :=
  ⟨[(10,.value actor),(11,.value (.field 22)),(12,.value q)],[],[]⟩
example : effect (operands (.result 852 0)) 1031 0x22 =
    some (.mint 1031 actor (.field 22) (.result 852 0)) := by decide +kernel
example : effect (operands (.arg 0)) 270 0x23 =
    some (.burn 270 actor (.field 22) (.arg 0)) := by decide +kernel
example : effect (operands (.arg 0)) 270 0x2c = none := by decide +kernel
""", ROOT / "formal")
