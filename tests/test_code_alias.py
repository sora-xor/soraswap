# SPDX-License-Identifier: Apache-2.0
"""Authority alias, control-flow, private return and source-name checks."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_header import artifact
from check_asset_access import check_bundle
from check_code_flow import image

ROOT = Path(__file__).resolve().parents[1]
AUTH = 0x600000A4
COPY = 0x20080A00
RET = 0x48000100
WORK = 0x20060001
DIRECT = (AUTH, COPY, 0x200A0700, 0x311F0800, 0x600000E0, RET)


class CodeAliasTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCells")

    def setUp(self):
        self.lines = ["import SoraSwap.CodeCells", "open SoraSwap SoraSwap.CodeImage SoraSwap.CodeAlias",
                      "set_option Elab.async false", "set_option maxRecDepth 16384",
                      "set_option maxHeartbeats 10000000",
                      "def machine : Machine Nat := ⟨id,313,fun _ _ _ _ => 911⟩"]
        self.index = 0

    def add(self, words, *, capture=0, reg=8, stops=(5,), entry=0, owner="test.alias", expected=True):
        i = self.index
        self.index += 1
        raw = artifact(pack(f"<{len(words)}I", *words), pc=entry * 4)
        args = f"x{i} {capture} {reg} {list(stops)}"
        self.lines += [image(i, owner, raw).source,
                       f"def x{i} : CodePolicy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
                       f"theorem accepted{i} : check {args} = {str(expected).lower()} := by decide +kernel"]
        if expected:
            self.lines.append(f"example : Verified {args} := verified accepted{i}")

    def test_direct_alias(self):
        self.add(DIRECT, owner="dlmm.dlmm_router")
        self.lines += [
            "example : bank (text raw0) machine [4,3,2,1,0] 8 = 313 := by decide +kernel",
            "example : bank (text raw0) machine [4,3,2,1,0] 10 = 911 := by decide +kernel",
            "example : Restored (text raw0) (group x0 0 8 [5]) machine [4,3,2,1,0] := noCalls rfl",
            # A short authority fragment alone cannot attest all four router sites.
            "example : CodeUser.check x0 = false := by decide +kernel",
        ]
        check_bundle("\n".join(self.lines), ROOT / "formal")

    def test_overwrite_and_bypass(self):
        for edit in (0x20080000, 0x01080606, 0x30081F18, 0x60000002):
            self.add((*DIRECT[:2], edit, *DIRECT[3:]), expected=False)
        self.add((0x62010027, *DIRECT[1:]), expected=False)
        self.add((AUTH, 0x20080900, *DIRECT[2:]), expected=False)
        self.add(DIRECT, entry=1, expected=False)
        self.add((*DIRECT, 0x4600FFFC), expected=False)  # jump to PC 2
        self.add((*DIRECT[:3], 0x46010003, *DIRECT[4:], RET), expected=False)
        self.add(DIRECT, stops=(1,), expected=False)
        self.add(DIRECT, stops=(), expected=False)
        check_bundle("\n".join(self.lines), ROOT / "formal")

    def test_private_return_has_a_real_premise(self):
        # N3x call 211 -> 63 rejoins at 212. Both variants have identical
        # control flow. Only the first preserves the value across the return.
        for change in (WORK, 0x20170001):
            words = [WORK] * 213
            words[63:65] = [change, RET]
            words[200:202] = [AUTH, 0x20170A00]
            words[211:213] = [0x4601FF6C, RET]
            self.add(words, capture=200, reg=23, stops=(212,), entry=200, owner="n3x.n3x_hub")
        self.lines += [
            "def path := [64,63,211,210,209,208,207,206,205,204,203,202,201,200]",
            "example : bank (text raw0) machine path 23 = 313 := by decide +kernel",
            "example : bank (text raw1) machine path 23 = 911 := by decide +kernel",
            "example : ¬ Restored (text raw1) (group x1 200 23 [212]) machine path := by",
            "  intro h",
            "  rw [path,Restored] at h",
            "  have eq := h.2 (by decide +kernel) ⟨211,63,313⟩ [] (by decide +kernel) (by decide)",
            "  have bad : bank (text raw1) machine path.tail 23 ≠ 313 := by decide +kernel",
            "  exact bad eq",
        ]
        check_bundle("\n".join(self.lines), ROOT / "formal")

    def test_return_cells(self):
        # PC 211 calls a private helper. While its r23 is spilled, the
        # helper calls a child that also writes r23 and its own slot.
        words = [WORK] * 213
        words[62] = 0x60000004
        words[66:69] = [0x311F1718, 0x20170001, 0x46010020]
        words[96] = 0x30171F18
        words[99:103] = [RET, 0x311F0618, 0x20170002, RET]
        words[211:213] = [0x4601FF6C, RET]
        self.lines += [
            "def group23 : Group := ⟨200,23,[212],[(211,63)],false⟩",
            "def plans := CodeReturns.plans 23",
        ]
        cases = [
            (None, 0), (66, 0x311F1618), (66, 0x311F1710),
            (96, 0x30171B18), (96, 0x30171F10), (96, 0x30161F18),
            (64, 0x46000004), (65, 0x20170001), (64, 0x46010024),
            (72, RET), (72, 0x46000019), (72, 0x311F0918),
            (72, 0x311F091C), (97, 0x20170003), (211, 0x4601FF6D),
        ]
        for i, (pc, word) in enumerate(cases):
            program = words.copy()
            if pc is not None:
                program[pc] = word
            encoded = pack(f"<{len(program)}I", *program)
            self.lines += [
                f"def code{i} : CodeFlow.Text := ⟨{len(program)},0x{encoded[::-1].hex()}⟩",
                f"example : CodeReturns.calls code{i} group23 = {str(pc is None).lower()} := by decide +kernel",
            ]
        visits = [211, *range(63, 69), 100, 101, 102, *range(69, 96)]
        self.lines += [
            f"def beforeLoad := {visits[::-1]}",
            "def cells := CodeFrames.frames code0 group23 plans machine beforeLoad",
            "example : CodeCells.target code0 group23 plans 96 cells = some 23 := by decide +kernel",
            "example : bank code0 machine beforeLoad 23 = 911 := by decide +kernel",
            "example : ¬ CodeFrames.Reads code0 group23 plans machine (96 :: beforeLoad) := by",
            "  intro h",
            "  have eq := h.2 ⟨⟨211,63,23⟩,some 23⟩ [] rfl List.mem_cons_self",
            "    rfl (by decide +kernel) 23 rfl",
            "  have wrong : bank code0 machine (96 :: beforeLoad) 23 ≠ 23 := by decide +kernel",
            "  exact wrong eq",
            "example : ∃ n, CodeCells.Extends code0 group23 machine n ∧",
            "    CodeFrames.Reads code0 group23 plans n (96 :: beforeLoad) :=",
            "  CodeCells.realize (CodeCells.supported (Or.inr rfl)) machine _",
        ]
        check_bundle("\n".join(self.lines), ROOT / "formal")

    def test_source_and_slot_correspondence(self):
        self.lines += [
            'def plan : CodeUser.Plan := ⟨"route_swap_impl","trader",1537,8,[1544,1601,1651,1708]⟩',
            'def row : CodeCatalog.Card := ⟨"dlmm.dlmm_router","route_swap_impl",0,1577,.transfer,18,'
            '[("trader",.reg 8),("amount_in",.reg 24)]⟩',
            "example : CodeUser.accepts row plan = true := by decide +kernel",
            'example : CodeUser.pending row = [("amount_in",.reg 24)] := by decide +kernel',
        ]
        for field in ['method := "other"', 'pc := 1578', 'args := [("user",.reg 8)]',
                      'args := [("trader",.reg 9)]', 'args := [("trader",.stack 8)]',
                      'args := [("trader",.reg 8),("trader",.reg 8)]']:
            self.lines.append(f"example : CodeUser.accepts {{row with {field}}} plan = false "
                              ":= by decide +kernel")
        check_bundle("\n".join(self.lines), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
