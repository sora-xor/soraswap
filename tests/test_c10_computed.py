# SPDX-License-Identifier: Apache-2.0
"""C10 margin collateral and perpetuals amount computation windows."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit
import check_c10 as flow


MARGIN = "margin.portfolio_margin"
PERPS = "perps.perps_engine"
PRELUDE = "import SoraSwap.CodeC10ComputeFailure\n" + flow.PRELUDE + "\nopen SoraSwap\n"

# Independent instruction fixtures. Their first PC is the call-specific
# computation after the common argument capture, not a public entrypoint.
MARKET = (
    0x31c7c048, 0x34500000, 0x205fc048, 0x20600001, 0x60010035, 0x205a8000,
    0x34500018, 0x60000056, 0x60000050, 0x203a8000, 0x20b00000, 0x0fa1ec00,
    0x40a00042, 0x2059c000, 0x34500019, 0x60010036, 0x303a8008, 0x20300010,
    0x20518000, 0x600000f0, 0x20b28000, 0x20a00001, 0x31a58000, 0x313d8008,
    0x20a58000, 0x30b50000, 0x40b0003c,
)
QUANTITY = (
    0x20520000, 0x600000e0, 0x20580000, 0x20600000, 0x20680000, 0x20700001,
    0x60010140, 0x203a8000, 0x2042c000, 0x20b00000, 0x0eaa2c00, 0x40a80031,
    0x20300010, 0x20518000, 0x600000f0, 0x20b28000, 0x20a80001, 0x31ad8000,
    0x313d8008, 0x20ad8000, 0x30b54000, 0x40b00030, 0x30b54008, 0x203d8000,
)
ABORT = (0x600000e0, 0x20600000, 0x20680000, 0x20700000, 0x20780000, 0x60000004)
MISSING = {
    1993: MARKET[:13],
    2071: (0x20c00010, 0x20560000, 0x600000f0, 0x20b28000, 0x20a80000,
           0x31ad8000, 0x20a58000, 0x4607ffc4),
    2018: MARKET[25:],
    2079: (0x20c0000f, 0x20480001, 0x40480004, 0x205e0000, 0x34500011, 0x4607f94c),
    368: ABORT,
}
INVALID = {
    8767: QUANTITY[:12],
    8827: (0x20300010, 0x20518000, 0x600000f0, 0x20b28000, 0x20a00000,
           0x31a58000, 0x31458008, 0x20ad8000, 0x4607ffd0),
    8787: QUANTITY[20:22],
    8836: (0x35400018, 0x20280001, 0x40280004, 0x205a0000, 0x34500019, 0x4607e18f),
    1048: ABORT,
}
PROVIDER = """
def provider (ptr status : Nat) : CodeC10Computed.Host where
  literal i := i+500
  encode t k n := if t = 500 ∧ n = 1 then k*2 else 0
  path t k := if t = 524 then 1000+k else 0
  read k := if k = 1048 then ptr else 0
  unpack t p := if t = 525 then 200+p else 0
  publish v := v+20
  convert v a b c d := if [a,b,c,d] = [0,0,0,1] then (v*10,status) else (0,1)
  allocate n := if n = 16 then 2048 else 0
def data (i : Nat) := if i = 608 then 777 else 0
"""


def _fragment(owner, blocks):
    # Only the fragment replay runs on this bare text buffer. The complete
    # image test below checks the C10 header, literal types and reachability.
    end = max(pc + len(words) for pc, words in blocks.items())
    chunks = []
    for pc, words in blocks.items():
        chunk = sum(word << (32*i) for i, word in enumerate(words))
        chunks.append(f"({chunk:#x} <<< {32*pc})")
    return f'⟨"{owner}",{4*end},{" + ".join(chunks)},0⟩'


class ComputedKernelTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10ComputeFailure", "SoraSwap.CodeC10Expressions")

    def test_fragment_words_and_offsets(self):
        lines = [PRELUDE, "open SoraSwap.CodeC10Computed"]
        for name, owner, pc, fixture, changes in [
            ("margin", MARGIN, 1993, MARKET, [
                (0, 0x31c7c040), (6, 0x34500015), (12, 0x41a00042),
                (14, 0x34500018), (23, 0x313d8000), (26, 0x40b0003b)]),
            ("perps", PERPS, 8767, QUANTITY, [
                (0, 0x20524000), (1, 0x60000050), (5, 0x20700000),
                (6, 0x60010141), (10, 0x0faa2c00), (22, 0x30b54000)]),
        ]:
            fragment = _fragment(owner, {pc: fixture})
            lines.append(f"example : raw {fragment} .{name} = words .{name} := by decide +kernel")
            for index, word in changes:
                changed = (*fixture[:index], word, *fixture[index+1:])
                bad = _fragment(owner, {pc: changed})
                lines.append(f"example : raw {bad} .{name} ≠ words .{name} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_error_boxes_branches_literals_and_abort(self):
        lines = [PRELUDE, "open SoraSwap.CodeC10ComputeFailure"]
        for name, owner, blocks, changes in [
            ("margin", MARGIN, MISSING, [
                (2075, 0x20a80001), (2078, 0x4607ffc5), (2019, 0x40b0003b),
                (2079, 0x20c0000e), (2081, 0x40480003), (2083, 0x34500010),
                (2084, 0x4607f94d), (373, 0x6000002c)]),
            ("perps", PERPS, INVALID, [
                (8833, 0x31458000), (8835, 0x4607ffd1), (8788, 0x40b0002f),
                (8836, 0x35400017), (8837, 0x20280000), (8840, 0x3450001a),
                (8841, 0x4607e18e), (1048, 0x60000050), (1052, 0x20780001)]),
        ]:
            lines.append(f"def {name}Path : File := {_fragment(owner, blocks)}")
            lines.append(f"example : raw {name}Path .{name} = words .{name} := by decide +kernel")
            for pc, word in changes:
                start = next(i for i in blocks if i <= pc < i + len(blocks[i]))
                mask = blocks[start][pc - start] ^ word
                lines.append(f"example : raw {{ {name}Path with raw := {name}Path.raw ^^^ "
                             f"({mask} <<< {32*pc}) }} .{name} ≠ words .{name} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_fallthrough_conditions_and_values(self):
        # The window records both guards, newest first. A zero in this
        # list disallows the fallthrough path. Actual error handlers are
        # outside the fragment, so only assert output values on success.
        check_bundle(PRELUDE + PROVIDER + f"""
open SoraSwap.CodeC10Computed
def marginFile : File := {_fragment(MARGIN, {1993: MARKET})}
def perpsFile : File := {_fragment(PERPS, {8767: QUANTITY})}
def collateralRun (p : Nat) := execute marginFile .margin (provider p 0) id data
def quantityRun (status : Nat) := execute perpsFile .perps (provider 0 status) id data
example : (collateralRun 400).valid ∧ (collateralRun 400).tests = [1,1] ∧
    (collateralRun 400).reg 20 = 2048 ∧ (collateralRun 400).mem 2056 = 777 ∧
    (collateralRun 400).mem 103 = 24 := by decide +kernel
example : (collateralRun 0).tests = [1,0] := by decide +kernel
example : (quantityRun 0).valid ∧ (quantityRun 0).tests = [1,1] ∧
    (quantityRun 0).reg 7 = 280 := by decide +kernel
example : (quantityRun 9).tests = [1,0] := by decide +kernel
""", ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_current_images(self):
        base = Path(os.environ["SORASWAP_C10_ARTIFACTS"])
        lines = ["import SoraSwap.CodeC10Expressions", PRELUDE]
        for i, name in enumerate((MARGIN, PERPS)):
            data = (base / Path(*name.split(".")).with_suffix(".to")).read_bytes()
            lines.append(flow.image(i, name, data).source)
            lines.append(f"def item{i} : CodeC10Policy.Loaded := ⟨raw{i},roots{i},certified{i}⟩")
        lines.extend([
            "def pair := [item0,item1]",
            "theorem valid : CodeC10Computed.All pair := CodeC10Computed.verified (by decide +kernel)",
            "theorem collateral : CodeC10Computed.Verified item0 .margin := valid item0 (.head _) _ rfl",
            "theorem converted : CodeC10Computed.Verified item1 .perps := valid item1 (.tail _ (.head _)) _ rfl",
            """
theorem lookupArgument {r : CodeC10Launch.Frame Nat String} {src : String → String}
    (trace : CodeC10Expressions.Trace item0 .margin r src) :
    CodeC10Upstream.Computations (CodeC10Computed.card .margin) r src :=
  (CodeC10Expressions.computed collateral trace).1
theorem convertedArgument {r : CodeC10Launch.Frame Nat String} {src : String → String}
    (trace : CodeC10Expressions.Trace item1 .perps r src) :
    CodeC10Upstream.Computations (CodeC10Computed.card .perps) r src :=
  (CodeC10Expressions.computed converted trace).1
""",
            "theorem failed : CodeC10ComputeFailure.All pair := CodeC10ComputeFailure.verified valid (by decide +kernel)",
            "theorem missing : CodeC10ComputeFailure.Verified item0 .margin := failed item0 (.head _) _ rfl",
            "theorem invalid : CodeC10ComputeFailure.Verified item1 .perps := failed item1 (.tail _ (.head _)) _ rfl",
            PROVIDER, """
open CodeC10ComputeFailure
def collateralError (ptr : Nat) := run raw0 .margin (provider ptr 0) id data
def quantityError (status : Nat) := run raw1 .perps (provider 0 status) id data
example : accepted (collateralError 0) ∧ (collateralError 0).posts = [517] ∧
    (collateralError 0).abort = some [537,15,0,0,0,0] ∧ ¬ accepted (collateralError 400) := by
  unfold accepted
  decide +kernel
example : accepted (quantityError 9) ∧ (quantityError 9).posts = [8,525] ∧
    (quantityError 9).abort = some [545,1627965731,0,0,0,0] ∧ ¬ accepted (quantityError 0) := by
  unfold accepted
  decide +kernel
def changeByte (f : File) (p : Nat) := {f with raw := f.raw ^^^ (1 <<< (8*p))}
example : ¬ errorLiteral (changeByte raw0 (CodeC10Literals.body raw0 17)) .margin := by
  decide +kernel
example : ¬ errorLiteral (changeByte raw1 (CodeC10Literals.finish raw1 25 - 1)) .perps := by
  decide +kernel
example : CodeC10Literals.scalar (changeByte raw1 (CodeC10Literals.start raw1 24)) 24 ≠
    some (reason .perps) := by decide +kernel
""",
            theorem_audit(("certified0", "certified1", "valid", "collateral", "converted",
                           "lookupArgument", "convertedArgument", "failed", "missing", "invalid")),
        ])
        check_bundle("\n".join(lines), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
