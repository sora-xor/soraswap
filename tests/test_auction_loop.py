# SPDX-License-Identifier: Apache-2.0
"""Offline mutation and execution controls for auction loop words."""
import json
from pathlib import Path
import re
from struct import pack_into, unpack_from
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_loop as proof


PROBE = """
import SoraSwap.AuctionLoop
open SoraSwap SoraSwap.AuctionLoop
open SoraSwap.AuctionErrors.Projection (Cause)

def start (first : Option Nat) : State where
  regs := fun i => match i with
    | 8 => .first first
    | 9 => .qty 0
    | 23 => .int 28
    | 24 => .int 1000000
    | 31 => .stack
    | _ => .unused
  frame := fun i => if i = 16 then .result else .unused
  output := fun _ => .qty 900

-- Independently feed selected row continuations using the observed index.
-- No supply or postcondition is baked into the interpreter.
def sample (bad : Nat) : Body := fun s => do
  let .int j := s.regs 3 | none
  if j = bad then return .error (.owner j (j+100))
  if j % 3 = 0 then return .ok (6243,s)
  let x := set (set s 3 (.qty j)) 5 (.int (j % 3))
  return .ok (6117,x)

-- Instantiate the universal body premise for a synthetic live bid.
def epoch : AuctionSettlement.Epoch := ⟨2,1000000,0,0,0,none,none⟩
def one : AuctionScan.Table :=
  ⟨some 7, fun j => some (100+j), fun _ => true, fun _ => some 9,
    fun _ => ⟨true,7,1000000,1⟩⟩
theorem consume (a : Nat × Nat) :
    AuctionErrors.Projection.visit one (fun _ => 1) 9 epoch 7 a = .ok (a.1+7,a.2) := by
  have value : AuctionSettlement.Projection.capacity epoch ⟨true,7,1000000,1⟩ = 7 :=
    by decide +kernel
  change Except.ok (a.1 + AuctionSettlement.Projection.capacity epoch ⟨true,7,1000000,1⟩,
    a.2) = _
  rw [value]
theorem oneRow : Faithful (sample 100) one (fun _ => 1) 9 8 epoch := by
  intro first h i a s _ inRange ready idx
  change some 7 = some first at h
  have firstEq := Option.some.inj h
  subst first
  have iz : i = 0 := by omega
  subst i
  rw [Nat.add_zero,consume]
  refine ⟨6117,set (set s 3 (.qty 7)) 5 (.int 1),?_,?_,Supply.bid rfl rfl⟩
  · simp [sample,idx]
  · exact ready

example : execute 8 (sample 100) (start (some 7)) = some (.ok ⟨7,0,0⟩) := by
  have lot : AuctionSettlement.Projection.lot epoch = 0 := by decide +kernel
  have ctx : Context (start (some 7)) epoch := ⟨rfl,rfl,rfl,rfl,by rw [lot]; rfl⟩
  rw [linked ctx (t := one) rfl oneRow]
  unfold AuctionErrors.Projection.totals
  rw [show one.first = some 7 from rfl]
  dsimp only
  rw [show 64 = 63+1 from rfl,AuctionErrors.Projection.rows,ite_eq_right (by decide),consume]
  rfl

def observe (stop : Nat) (b : Body) (first : Option Nat) : List Nat :=
  match execute stop b (start first) with
  | some (.ok x) => [x.bid,x.ask,x.volume]
  | some (.error .first) => [28]
  | some (.error (.owner j id)) => [24,j,id]
  | _ => []

def cursor (i : Nat) : State :=
  {start (some 8) with frame := fun n => if n = 40 then .int i else .unused}

def pc (s : State) (ws : List Nat) := (run 100 5941 s ws).map Prod.fst
example : pc (cursor 63) limitTest = some 5946 := by rfl
example : pc (cursor 64) limitTest = some 6250 := by rfl
example : pc (cursor 63) (limitTest.set 0 0x340b0002) = some 6250 := by rfl
example : pc (cursor 64) (limitTest.set 4 0x46000130) = some 6249 := by rfl
example : pc (cursor 63) (limitTest.set 3 0x400a0002) = some 6250 := by rfl
example : target 6151 0x4600ff2e 0 = some 5941 := by rfl
example : target 6151 0x4600ff2f 0 = some 5942 := by rfl
example : target 6151 0x4601ff2e 0 = none := by rfl
example : ptr 64 = some .path := by rfl
example : step 5 (start none) 0x30161f03 = none := by rfl

-- Invalid continuation, wrong field type and offset damage must not be
-- accepted as successful body execution or a nominal order error.
def wrongPC : Body := fun s => some (.ok (6136,s))
def wrongType : Body := fun s => some (.ok (6117,set s 5 (.int 1)))
def damaged : Body := fun s => some (.ok (6243,{s with frame := fun _ => .unused}))
#eval [observe 9 wrongPC (some 8), observe 9 wrongType (some 8), observe 9 damaged (some 8),
  observe 100 (sample 8) none, observe 100 (sample 18) (some 8),
  observe 100 (sample 71) (some 8), observe 100 (sample 72) (some 8)] ++
  [7,8,9,10,11,13,20,71,72,73,100].map (fun stop => observe stop (sample 500) (some 8))
"""


def oracle(stop):
    rows = range(8, min(stop, 8+64))
    bids = sum(i for i in rows if i % 3 == 1)
    asks = sum(i for i in rows if i % 3 == 2)
    return [bids, asks, min(bids, asks)]


class AuctionLoop(unittest.TestCase):
    def test_kernel_and_counted_loop(self):
        build_lean_modules("SoraSwap.AuctionLoop")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", text=True, input=PROBE, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1500])
        expected = [[], [], [], [28], [24, 18, 118], [24, 71, 171], oracle(100)]
        expected += [oracle(n) for n in (7, 8, 9, 10, 11, 13, 20, 71, 72, 73, 100)]
        self.assertEqual(json.loads(result.stdout), expected)

    def test_each_word_and_interpreter(self):
        # Independent of a local compiler install. The mandatory artifact
        # gate separately checks all words against the compiled image.
        model = proof.MODEL.read_text()
        code = bytearray(4 * proof.LENGTH)
        positions = set()
        for name, (pc, count) in proof.BLOCKS.items():
            words = model.split(f"def {name} : List Nat :=", 1)[1].split("]", 1)[0]
            opcodes = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{8}", words)]
            pack_into(f"<{count}I", code, pc*4, *opcodes)
            positions.update(range(pc, pc+count))
        self.assertEqual(len(positions), 111)
        proof.fragments(code, model)
        for pc in positions:
            with self.subTest(pc=pc):
                changed = code.copy()
                changed[pc*4] ^= 1
                with self.assertRaises(ValueError):
                    proof.fragments(changed, model)
        for old in ("0x4600ff2e", "0x6201010c", "0x400a0002", ".int 64", "x ≥ y",
                    "s.frame 40", "s.regs 7", "Supply u a pc v", "loop stop body u 64"):
            with self.subTest(old=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.fragments(code, model.replace(old, "changed", 1))

    @unittest.skipUnless(proof.ARTIFACT.is_file(), "compiled image checked in the artifact lane")
    def test_real_image_and_generation(self):
        proof.check()
        artifact = proof.ARTIFACT.read_bytes()
        model = proof.MODEL.read_text()
        offsets = [0, 53, 7315, proof.DIRECTORY+4, proof.START-1,
                   proof.START + 4*5944, proof.START + 4*5964, proof.START + 4*6151]
        for slot in proof.POINTERS.keys() | {3, 17}:
            descriptor, = unpack_from("<Q", artifact, proof.DIRECTORY + 16 + slot*8)
            offsets.append(proof.DIRECTORY + descriptor % (1 << 56))
        for offset in offsets:
            with self.subTest(offset=offset):
                changed = bytearray(artifact)
                changed[offset] ^= 1
                with self.assertRaises(ValueError):
                    proof.image(bytes(changed), model)
        budget, mapping = proof.posting.sidecars(proof.ARTIFACT, artifact)
        source = proof.RETAINED.read_bytes()
        for table, pc, key in ((budget, 5851, "frame_bytes"), (budget, 1003, "byte_end"),
                               (mapping, 5941, "byte_start"),
                               (mapping, 6136, "pc_end"), (mapping, 6250, "byte_end")):
            row, = [r for r in table if r["pc_start"] == pc*4]
            row[key] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source)
            row[key] -= 1
        with self.assertRaises(ValueError):
            proof.locations(budget, mapping, b" " + source)


if __name__ == "__main__":
    unittest.main()
