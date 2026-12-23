# SPDX-License-Identifier: Apache-2.0
"""Swap argument flow, public dispatch, accounting and rollback."""

import json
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
import check_fill_entry as entry  # noqa: E402

posting = entry.posting
reader = entry.reader
BUILD = os.environ.get("SORASWAP_C10_ARTIFACTS")
POOL = Path(BUILD) / "dlmm/dlmm_pool.to" if BUILD else reader.ARTIFACT
PROBE = r"""
import Lean
import SoraSwap.FillRoute
import SoraSwap.TwammExample
open SoraSwap FillRoute
namespace RouteProbe
open TwammExample (u market pool before funded snapshot)
def stale : FillHeap.Heap := fun _ => .raw 18446744073709551615
def s := SwapHistory.turn true before.inventory
def who := caller market 2
def order (sel : Selector) (low : Nat) := prepare pool who sel (100*u) low 4096 s stale
def draft := result pool who (100*u) (100*u) (99*u) s
def paid := Ledger.commit market.auth before.ledger draft.ops
def view := observe true before
def stop : Ledger.Admit 5 := fun _ op => op.asset == 0
def after (auth : Ledger.Admit 5) := commit auth view (order (.direct true) (99*u))
def summary (st : Snapshot 5) : List Nat := Id.run do
  let some (k,bin) := st.views 0 | return []
  return [st.ledger.balance 0 2,st.ledger.balance 1 2,st.ledger.balance 0 0,st.ledger.balance 1 0,
    k.toNat,(bin true).reserve,(bin true).pot,(bin false).reserve,
    st.ledger.supply 0,st.ledger.supply 1]

theorem ready : order (.direct true) (99*u) = some draft := by
  unfold order
  rw [proposed (selected who true) (by unfold FillHeap.Allocated; decide) (SwapHistory.links funded snapshot)
    (used := 100*u) (paid := 99*u) rfl]
  rfl

example : SwapHistory.History market before (SwapHistory.swapped before pool (100*u) paid) :=
  (history (old := stale) (actor := 2) (selector := .direct true) (amount := 100*u)
    (low := 99*u) (base := 4096) (after := paid) funded .first snapshot
    (by unfold FillHeap.Allocated; decide) ready rfl).1

example : after stop = view := by
  unfold after
  rw [ready]
  exact rollback (by intro d eq; cases eq; rfl)

def changed (pc w start : Nat) (base quote : Bool) :=
  FillEntry.run (fun i => if i = pc then some w else FillEntry.program i) start base quote

def mutations :=
  [-- Replace the trader or minimum with the input amount, or flip required-fill or direction.
   changed 7073 0x31c7c030 7060 false false != some (FillEntry.select true true),
   changed 7076 0x31c7c048 7060 false false != some (FillEntry.select true true),
   changed 7077 0x34d80000 7060 false false != some (FillEntry.select true true),
   changed 7116 0x34d80009 7097 false false != some (FillEntry.select true false),
   -- Corrupt the direct target or reverse the asset-not-in-pool branch.
   changed 7085 0x460ffeba 7060 false false != some (FillEntry.select true true),
   changed 7025 0x41180004 6971 false false != some (.refused 28),
   -- Pass the wrong plan argument, overwrite a result slot, or load a different list handle.
   changed 6783 0x31b7c0b0 6758 false false != some (.ready FillEntry.request (.data .fills) (.data .active)),
   (changed 6792 0x31efc038 6758 false false).isNone,
   changed 6795 0x3037c0c8 6758 false false != some (.ready FillEntry.request (.data .fills) (.data .active)),
   -- Lose a callee-saved register or the caller link.
   (changed 6768 0x3147c080 6758 false false).isNone,
   (changed 7094 0x300fc010 7060 false false).isNone]

#eval IO.println (Lean.toJson [summary (after market.auth),summary (after stop),
  summary (commit market.auth view (order (.exact 0) (99*u))),mutations.map Bool.toNat,
  [(order (.exact 12) 0).isNone,(order (.direct true) (100*u)).isNone,
    (order (.direct false) 0).isNone].map Bool.toNat]).compress
end RouteProbe
"""


class FillEntryProof(unittest.TestCase):
    def test_public_calls_and_accounting(self):
        build_lean_modules("SoraSwap.FillRoute", "SoraSwap.TwammExample")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
            input=PROBE, text=True, capture_output=True, timeout=180,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1700])
        direct, refused, generic, mutations, failed = json.loads(result.stdout)
        # Amounts are multiples of TwammExample.u. The fifth value is a bin key.
        self.assertEqual(direct, [n * 10**13 for n in (100, 99, 1100, 901, 0, 1099, 1, 901, 1207, 1207)])
        self.assertEqual(generic, direct)
        self.assertEqual(refused, [n * 10**13 for n in (200, 0, 1000, 1000, 0, 1000, 0, 1000, 1207, 1207)])
        self.assertEqual(mutations, [1] * 11)
        self.assertEqual(failed, [1, 1, 1])


@unittest.skipUnless(BUILD or POOL.is_file(), "requires a local profile build")
class FillEntryArtifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.artifact = POOL.read_bytes()
        cls.model = entry.MODEL.read_text()
        cls.source = (reader.ROOT / posting.SOURCE).read_bytes()

    def test_coverage(self):
        entry.check(POOL)
        ranges = [*entry.BLOCKS.values(), *reader.BLOCKS.values(), *posting.BLOCKS.values(),
                  *posting.PAYMENT_BLOCKS.values(), *credit.BLOCKS.values()]
        self.assertEqual(sorted(i for pc, size in ranges for i in range(pc, pc + size)), [
            *range(96, 102), *range(1644, 1699), *range(2304, 2438), *range(3052, 3176),
            *range(4257, 4325), *range(6758, 7134),
        ])

    def test_instructions(self):
        for start, count in entry.BLOCKS.values():
            for pc in range(start, start + count):
                code = bytearray(self.artifact[-4 * reader.LENGTH:])
                code[pc * 4] ^= 1
                with self.subTest(pc=pc), self.assertRaises(ValueError):
                    posting.blocks(code, self.model, entry.BLOCKS)

    def test_dispatch_and_schemas(self):
        for a, b in entry.PUBLIC:
            for pos in (a + 4, self.artifact.index(b"AssetOps", a, b),
                        self.artifact.index(b"min_out", a, b), b - 8):
                changed = bytearray(self.artifact)
                changed[pos] ^= 1
                with self.subTest(pos=pos), self.assertRaises(ValueError):
                    entry.callable_roots(changed)
        for _, offset, *_ in entry.ROOTS:
            changed = bytearray(self.artifact)
            changed[offset + changed[offset]] ^= 1
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                entry.callable_roots(changed)

    def test_targets(self):
        for pc in (6790, 7028, 7040, 7059, 7085, 7122):
            for bit in (0, 18, 19, 24):
                changed = bytearray(self.artifact)
                changed[4 * (pc - reader.LENGTH) + bit // 8] ^= 1 << (bit % 8)
                with self.subTest(pc=pc, bit=bit), self.assertRaisesRegex(ValueError, f"jump at word {pc}"):
                    entry.callable_roots(changed)

    def test_scalars(self):
        for i in [0, *entry.WORDS]:
            changed = bytearray(self.artifact)
            descriptor, = unpack_from("<Q", changed, posting.DIRECTORY + 16 + 8*i)
            changed[posting.DIRECTORY + descriptor % (1 << 56)] ^= 1
            with self.subTest(i=i), self.assertRaises(ValueError):
                entry.literals(changed, self.model)

        for old, new in (("x 5 => return put t x (.raw 6)", "x 5 => return put t x (.raw 5)"),
                         ("full then 9 else 0", "full then 0 else 9"),
                         ("reg s 10 ≠ .lit 4", "reg s 10 ≠ .lit 0"),
                         ("def directBase", "-- def directBase")):
            self.assertIn(old, self.model)
            with self.subTest(old=old), self.assertRaises(ValueError):
                entry.literals(self.artifact, self.model.replace(old, new))

    def test_statement_bindings(self):
        budget, mapping = posting.sidecars(POOL, self.artifact)
        for original in (b"context::authority()", b"authorize(AssetOps)", b"require_full_fill: 1",
                         b"coin == BaseAsset ? amount_in", b"coin == QuoteAsset ? amount_in",
                         b"coin != ((input_asset == old(BaseAsset)"):
            self.assertIn(original, self.source)
            with self.subTest(original=original), self.assertRaises(ValueError):
                entry.locations(budget, mapping, self.source.replace(original, b" " * len(original)))


if __name__ == "__main__":
    unittest.main()
