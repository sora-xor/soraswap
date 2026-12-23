# SPDX-License-Identifier: Apache-2.0
"""Exercise the DLMM fee-credit interpreter and its local pool bindings."""

import os
from pathlib import Path
from struct import unpack_from
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fill_credit as credit  # noqa: E402

reader = credit.reader
BUILD = os.environ.get("SORASWAP_C10_ARTIFACTS")
POOL = Path(BUILD) / "dlmm/dlmm_pool.to" if BUILD else reader.ARTIFACT
posting = credit.posting

PROBE = r"""
import SoraSwap.FillCredit
open SoraSwap FillCredit

set_option maxRecDepth 70000
set_option maxHeartbeats 3000000

def w : SwapExecution.Write := ⟨-7,12,30,2⟩
def books : SwapFees.Inventory := fun _ dir =>
  if dir then ⟨4,13,11,3,[]⟩ else ⟨9,0,0,3,[]⟩

def observe (dir : Bool) (key : Int) (a : Bool) : Option (Nat × Nat × Nat) := do
  let s ← project w dir key (reserved w books) true dir
  return ((s a).reserve,(s a).pot,(s a).growth)

-- Existing base pot, absent quote pot and distinct input/output balances.
example : observe true (-7) true = some (12,15,11 + 6666666666666666666666666666) := by
  unfold observe project
  rw [trace]
  decide +kernel
example : observe true (-7) false = some (30,0,0) := by
  unfold observe project
  rw [trace]
  decide +kernel
example : observe false (-7) false = some (30,2,6666666666666666666666666666) := by
  unfold observe project
  rw [trace]
  decide +kernel
example : observe false (-8) true = some (4,13,11) := by
  unfold observe project
  rw [trace]
  decide +kernel
example : ¬ faithful (books (-7) true) false := by simp [faithful,books]
example : run ⟨true,false,.absent,false⟩ program initial 256 = some (.returned []) := by
  decide +kernel
example : run ⟨false,true,.zero,true⟩ program initial 256 =
    some (.zeroDivisor [.read .shares]) := by decide +kernel
example : run ⟨false,false,.absent,true⟩ program initial 256 =
    some (.zeroDivisor [.read .shares]) := by decide +kernel

def altered (atPC word : Nat) : Option Outcome :=
  run ⟨false,true,.positive,true⟩
    (fun pc => if pc = atPC then some word else program pc) initial 256

-- Valid but wrong selector writes the prior base values to the quote pot.
example : altered 2372 0x34500031 = some (.returned
    [.read .shares,.read .base,.store .quote (some .base) (some .base)]) := by decide +kernel
-- Changed getter reads the wrong side even when the write target stays correct.
example : altered 3065 0x34500031 = some (.returned
    [.read .shares,.read .quote,.store .base (some .quote) (some .quote)]) := by decide +kernel
-- Wrong rounding, scale, encoded key, pair order and saved r7 slot fail closed.
example : altered 2335 0x20380003 = none := by decide +kernel
example : altered 2339 0x3460000c = none := by decide +kernel
example : altered 2366 0x31bfc050 = none := by decide +kernel
example : altered 2376 0x3147c058 = none := by decide +kernel
example : altered 2430 0x303fc020 = none := by decide +kernel
"""


class FillCreditTests(unittest.TestCase):
    def test_kernel(self):
        build_lean_modules("SoraSwap.FillCredit")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
            input=PROBE, text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1500])


# Discovery may precede lint. The direct checker after the local rebuild
# requires the image, native build record and both compiler sidecars.
@unittest.skipUnless(BUILD or POOL.is_file(), "requires a freshly compiled local DLMM pool")
class FillCreditArtifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.artifact = POOL.read_bytes()
        cls.code = cls.artifact[-4 * reader.LENGTH:]
        cls.model = credit.MODEL.read_text()
        cls.source = (ROOT / posting.SOURCE).read_bytes()
        cls.budget, cls.mapping = posting.sidecars(POOL, cls.artifact)

    def test_local_build(self):
        credit.check(POOL)
        self.assertEqual(sorted(pc for start, size in credit.BLOCKS.values()
                                for pc in range(start, start + size)),
                         [*range(1644, 1699), *range(2304, 2438), *range(3052, 3176)])

    def test_program(self):
        for name, (start, count) in credit.BLOCKS.items():
            for pc in range(start, start + count):
                changed = bytearray(self.code)
                changed[4 * pc] ^= 1
                with self.subTest(pc=pc), self.assertRaisesRegex(ValueError, name):
                    credit.fragments(changed, self.model)
        for old, new in (("def quoteGetter", "-- def quoteGetter"),
                         ("0x3450002f", "0x34500031"), ("13 => some 2", "13 => some 1"),
                         ("then 19 else 48", "then 48 else 19"),
                         ("47 => some (.name .base)", "47 => some (.name .quote)")):
            self.assertIn(old, self.model)
            with self.subTest(old=old), self.assertRaises(ValueError):
                credit.fragments(self.code, self.model.replace(old, new))

    def test_literals(self):
        base = posting.DIRECTORY
        table = unpack_from(f"<{posting.COUNT}Q", self.artifact, base + 16)
        offsets = [base + (entry % (1 << 56)) for entry in table]
        for i in credit.WORDS:
            changed = bytearray(self.artifact)
            changed[offsets[i]] ^= 1
            with self.subTest(index=i), self.assertRaisesRegex(ValueError, f"literal {i}"):
                credit.literals(changed)
        for i in credit.POINTERS:
            start, end = offsets[i], offsets[i + 1]
            for pos in (start + 1, end - 33):
                changed = bytearray(self.artifact)
                changed[pos] ^= 1
                changed[end - 32:end] = posting.iroha_hash(changed[start + 7:end - 32])
                with self.subTest(index=i, pos=pos), self.assertRaisesRegex(ValueError, f"literal {i}"):
                    credit.literals(changed)

    def test_getters(self):
        for target, caller, offset in credit.CALLS:
            for pos in (offset + 2, offset + 11, offset + 29, offset + self.artifact[offset]):
                changed = bytearray(self.artifact)
                changed[pos] ^= 1
                with self.subTest(pc=target, pos=pos), self.assertRaisesRegex(ValueError, "CNTR"):
                    credit.callable_roots(changed)
            for bit in (0, 18, 19, 24):
                changed = bytearray(self.artifact)
                changed[4 * (caller - reader.LENGTH) + bit // 8] ^= 1 << (bit % 8)
                with self.subTest(pc=caller, bit=bit), self.assertRaisesRegex(ValueError, f"call at word {caller}"):
                    credit.callable_roots(changed)

    def test_source(self):
        for fn in credit.BODIES:
            rows = [dict(r, frame_bytes=64) if r["function_name"] == fn else r for r in self.budget]
            with self.subTest(frame=fn), self.assertRaisesRegex(ValueError, fn):
                credit.locations(rows, self.mapping, self.source)
            rows = [r for r in self.mapping if r["function_name"] != fn]
            with self.subTest(missing=fn), self.assertRaisesRegex(ValueError, fn):
                credit.locations(self.budget, rows, self.source)
        for a, b in ((b"Rounding::floor", b"Rounding::ceil "), (b"BinFeePotBase", b"BinFeePotTest")):
            with self.subTest(source=a), self.assertRaisesRegex(ValueError, "source"):
                credit.locations(self.budget, self.mapping, self.source.replace(a, b))


if __name__ == "__main__":
    unittest.main()
