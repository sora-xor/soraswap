# SPDX-License-Identifier: Apache-2.0
"""Run two small C10 guests through the routed quantity delivery check."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle


class DlmmDelivery(unittest.TestCase):
    def test_relocated_quantity(self):
        build_lean_modules("SoraSwap.CodeC10DlmmDelivery", "SoraSwap.StatePrincipals")
        check_bundle("""
import SoraSwap.CodeC10DlmmDelivery
import SoraSwap.StatePrincipals

open SoraSwap
open CodeC10Image (File Root Certified)
open CodeC10GuestCalls (Invocation)
open CodeC10ControlStep (Bank)
open CodeC10Region (Memory Store)
open CodeC10WordMemory (store applyStore)
open CodeC10ArgumentHeap (copy)
open CodeC10DlmmDelivery (Evidence check)
open NoritoChecksum (Bytes little)
open CompactField (pack vector)
open StatePrincipals (codec)

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

-- Minimal one-root images with strict frame directories, following CodeC10FrameChecks.
-- This exercises the transport component independently of signed swap admission.
def padding (n : Nat) : Bytes := (List.replicate n [1,0]).flatten
def raw (xs : Bytes) := xs.foldr (fun b n => b.toNat + 256 * n) 0

def image (owner : String) (r : Root) (code : List CodeC10Word.Inst) : File :=
  let row := pack (pack r.method.toUTF8.data.toList) ++ padding 11 ++ pack (little 8 0)
  let single := pack ([0x43,0x53,0x31,0] ++ little 8 1 ++ [5,2])
  let desc := pack (little 8 0) ++ pack (little 4 16) ++ single ++ single
  let body := padding 2 ++ pack (little 32 CodeC10Header.abi) ++ pack (little 8 0) ++
    padding 4 ++ pack (vector [row]) ++ pack (vector [desc]) ++ padding 4
  let crc := CodeC10Header.fold body.length (raw body) NoritoChecksum.mask.toNat
  let pad := (4 - body.length % 4) % 4
  let header := little 15 0x0101004d5649 ++ [1] ++ little 32 CodeC10Header.abi ++
    little 4 0x52544e43 ++ little 4 (40 + body.length) ++ little 23 CodeC10Header.frame ++
    little 8 body.length ++ little 8 (crc ^^^ NoritoChecksum.mask.toNat) ++ [2] ++ body ++
    little 4 0x424c544c ++ little 4 1 ++ little 4 pad ++ little 4 8 ++
    little 7 24 ++ [1] ++ little (8 + pad) 0
  let xs := header ++ code.flatMap fun w => little 4 (CodeC10Word.encode w)
  ⟨owner,xs.length,raw xs,header.length⟩

-- Copy the pointer in the observed slot into the guest's own return table.
def forward : List CodeC10Word.Inst :=
  [.immediate 0x30 16 14 0,.store 16 12 0,.immediate 0x20 10 12 0,.immediate 0x48 0 1 0]

def swap : Root := ⟨"swap_exact_in_base",0,0⟩
def route : Root := ⟨"route_exact_in_base",0,16⟩
def poolFile := image "dlmm.dlmm_pool" swap forward
def routerFile := image "dlmm.dlmm_router" route (.syscall 0xa9 :: forward)

theorem poolImage : Certified poolFile [swap] :=
  CodeC10Image.certify 0 2 [[]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem routerImage : Certified routerFile [route] :=
  CodeC10Image.certify 16 3 [[(0xa9,[])]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def regs : Bank
  | 10 => 0x100000
  | 11 | 13 | 15 => 1
  | 12 => 0x100008
  | 14 => 0x100020
  | _ => 0

def blank : Memory := fun _ => 0xa5
def packet := NumericFrame.envelope ⟨.quantity,25,0⟩
def amount := 25 * 10^28
def pool : Invocation :=
  ⟨⟨"dlmm.dlmm_pool.swap_exact_in_base",true,.anyone,.none⟩,
   ⟨⟨poolFile,[swap],poolImage⟩,1000,fun _ _ _ _ => none⟩,swap,regs,
   applyStore (copy blank 0x110000 packet) (store 0x100020 0x110000),3⟩

-- Only the dispatch host initializes the router's slot and fresh envelope.
-- The router must read the relocated pointer, which differs from the pool's.
def router (data : Bytes) : Invocation :=
  let payload : Store := ⟨⟨0x200000,0x200000 + data.length⟩,fun i => (data[i]?.getD 0).toBitVec⟩
  ⟨⟨"dlmm.dlmm_router.route_exact_in_base",true,.anyone,.via pool.source.name .none⟩,
   ⟨⟨routerFile,[route],routerImage⟩,1000,fun n id b _ => do
     guard (n = 0 ∧ id = 0xa9)
     return ⟨[],[payload,store (b 14).toNat 0x200000]⟩⟩,route,regs,blank,4⟩

def dispatch : CodeC10DlmmChild.Dispatch :=
  ⟨0,"fixture",⟨pool.source,pool.ctx,pool.root,pool.steps,CodeC10ArgumentHeap.fresh,
    pool.regs,pool.mem⟩⟩
def proof : Evidence :=
  ⟨⟨0x100040,0,[],[]⟩,⟨0x100040,0x200000⟩,⟨0x310000,[],[]⟩⟩

example : CodeC10PoolRead.read codec ⟨0x120000,0,[],[]⟩ pool.ctx pool.root pool.regs
    pool.mem pool.steps = some (amount,packet) := by decide +kernel

example : check codec (router packet) pool dispatch proof amount packet =
    some (little 8 0x200000 ++ packet) := by decide +kernel

-- Keep the actual runs fixed and corrupt only the public envelope or quantity.
example : check codec (router packet) pool dispatch proof amount (packet.set 2 2) = none ∧
    check codec (router packet) pool dispatch proof (amount + 1) packet = none := by
  decide +kernel

-- Even a well-formed different return in the router cannot replace the pool output.
def other := NumericFrame.envelope ⟨.quantity,26,0⟩
example : CodeC10PoolRead.read codec proof.router (router other).ctx route regs blank 4 =
      some (26 * 10^28,other) ∧
    check codec (router other) pool dispatch proof (26 * 10^28) other = none ∧
    check codec (router (packet.set 2 2)) pool dispatch proof amount packet = none := by
  decide +kernel

-- A private byte at relocation time must block an otherwise public return.
def masked : Evidence := {proof with
  target := {proof.target with labels := [⟨0x200001,0x200002⟩]}}
example : check codec (router packet) pool dispatch masked amount packet = none := by
  decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
